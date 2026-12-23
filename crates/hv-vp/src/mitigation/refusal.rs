// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Whether hv starts where a CPU lacks a fix against a speculation vulnerability that affects it
//! (docs/architecture/partitions-and-world-switch.md, "Speculation mitigations"; owner decision,
//! 2026-12-22). hv refuses to start on a CPU that's known to lack one (`Enumerated::missing`),
//! unless hv.toml's development-only override lets it (`SpecCtrl::refusal`). It only warns of two
//! kinds of CPU:
//! - one that doesn't say whether it has the fix against TSA, as none of AMD's family 19h does, or
//!   against RFDS: a refusal would keep hv off it even with current microcode (`Gaps::known`, with
//!   the two other gaps that a CPU may not tell, where hv is strict);
//! - one below v0's floor for AMD's CPUs (`Enumerated::below_floor`), which runs the root but no
//!   children.
//!
//! [`Refused`] says why, in the words of hv's log, so that tools that predict hv's refusals off the
//! machine print hv's own line. hv's glue doesn't ask for the decision yet, and warns of every gap
//! until it does (#2794).

use core::fmt;

use vstd::prelude::*;

use super::{Enumerated, Gaps, SpecCtrl};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(test)]
mod tests;

verus! {

/// hv's refusal to start on the CPU that it numbers `cpu`, which lacks what `gaps` names, as hv's
/// log says it after `hv: error: `.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refused {
    pub cpu: u32,
    pub gaps: Gaps,
}

impl Gaps {
    /// The gaps that hv takes the CPU to have, by what the CPU reports: all but `tsa_unknown` and
    /// `rfds`, where it says neither that the vulnerability spares it nor that it has the fix.
    /// Microcode doesn't close every one of them: some CPUs never had what the mitigation needs, and
    /// an outer hypervisor may hide it, or drop hv's write (`lfence`).
    ///
    /// Two that stay may be open on a CPU whose current microcode has the fix, since it doesn't say
    /// so: `mmio`, on an 11th-generation Core that enumerates neither FB_CLEAR nor the three bits by
    /// which MMIO stale data spares it, where hv is strict by the owner's decision (2026-12-22); and
    /// `ibpb_brtype`, on Zen 2's models 90h and 91h, which AMD's SRSO paper leaves out of the models
    /// whose IBPB drops the predicted types of branches.
    pub open spec fn spec_known(self) -> Gaps {
        Gaps { tsa_unknown: false, rfds: false, ..self }
    }

    /// The gaps that the CPU is known to have, as `spec_known` says.
    #[verifier::when_used_as_spec(spec_known)]
    pub fn known(self) -> (g: Gaps)
        ensures
            g == self.known(),
    {
        Gaps { tsa_unknown: false, rfds: false, ..self }
    }
}

impl Enumerated {
    /// What this CPU is known to lack and needs, with `value` as hv's IA32_SPEC_CTRL, so that hv
    /// refuses to start on it: its known gaps, if any, unless it's below v0's floor for AMD's CPUs,
    /// and so runs no children.
    pub open spec fn spec_missing(self, value: SpecCtrl) -> Option<Gaps> {
        let known = self.gaps_of(value).known();
        if known.any() && !self.below_floor() {
            Some(known)
        } else {
            None
        }
    }

    /// What this CPU is known to lack and needs, as `spec_missing` says.
    #[verifier::when_used_as_spec(spec_missing)]
    pub fn missing(self, value: SpecCtrl) -> (r: Option<Gaps>)
        ensures
            r == self.missing(value),
    {
        let known = self.gaps(value).known();
        if known.any() && !self.below_floor() {
            Some(known)
        } else {
            None
        }
    }
}

impl SpecCtrl {
    /// The first of `cpus` that hv refuses to start on, with this value as hv's IA32_SPEC_CTRL: one
    /// that's known to lack a fix that it needs (`Enumerated::missing`). `None` exactly where no CPU
    /// is, or where hv.toml's development-only override, `allowed`, lets hv start without the fixes.
    pub fn refusal(self, cpus: &[Enumerated], allowed: bool) -> (r: Option<usize>)
        ensures
            r is None <==> allowed || forall|i: int|
                0 <= i < cpus@.len() ==> (#[trigger] cpus@[i]).missing(self) is None,
            r matches Some(i) ==> {
                &&& i < cpus@.len()
                &&& cpus@[i as int].missing(self) is Some
                &&& forall|j: int| 0 <= j < i ==> (#[trigger] cpus@[j]).missing(self) is None
            },
    {
        if allowed {
            return None;
        }
        let mut i = 0;
        while i < cpus.len()
            invariant
                !allowed,
                i <= cpus@.len(),
                forall|j: int| 0 <= j < i ==> (#[trigger] cpus@[j]).missing(self) is None,
            decreases cpus@.len() - i,
        {
            if cpus[i].missing(self).is_some() {
                return Some(i);
            }
            i += 1;
        }
        None
    }
}

/// Names each gap by its vulnerability and what's missing, separated by semicolons. Verus has no
/// model of `core::fmt`, so it skips this (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for Gaps {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let named = [
            (self.branch_target, "IBRS or Automatic IBRS, against branch target injection"),
            (
                self.ibpb,
                "IBPB, against Spectre v2 across partitions (on AMD, as leaf 80000008H enumerates \
                 it; hv issues none without it)",
            ),
            (self.ibpb_brtype, "an IBPB that drops the predicted branch types, against SRSO"),
            (
                self.ibpb_ret,
                "an IBPB that clears the return predictions (IBPB_RET), which the RSB fill doesn't \
                 under ERAPS",
            ),
            (self.tsa, "a VERW that clears what TSA reads"),
            (
                self.tsa_unknown,
                "knowing whether VERW clears what TSA reads (family 19h doesn't say)",
            ),
            (
                self.lfence,
                "a dispatch-serializing LFENCE, which hv's fences need (DE_CFG's LFENCE_SERIALIZE \
                 didn't read back set)",
            ),
            (self.l1tf, "L1D_FLUSH, against L1TF"),
            (self.mds, "a VERW that clears the buffers, against MDS and TAA"),
            (self.mmio, "a VERW that clears the fill buffers, against MMIO stale data"),
            (
                self.rfds,
                "a VERW that clears the register files, against RFDS, which it doesn't say spares it",
            ),
        ];
        let mut first = true;
        for (_, name) in named.iter().filter(|(gap, _)| *gap) {
            if !first {
                f.write_str("; ")?;
            }
            f.write_str(name)?;
            first = false;
        }
        Ok(())
    }
}

/// Says that hv refuses to start, on which CPU, and why, as hv's log does. Verus skips this, as it
/// does `Gaps`'s.
#[verifier::external]
impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "hv refuses to start: CPU {} lacks {}; hv loads no microcode, so only newer firmware, a \
             newer CPU, or the hypervisor below hv, if any, may provide them",
            self.cpu,
            self.gaps,
        )
    }
}

} // verus!
