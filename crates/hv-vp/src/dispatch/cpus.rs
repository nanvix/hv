// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The CPUs on which DispatchVp runs children (hv-spec's `Platform::child_cpus`), as the checks
//! that hv's glue makes before every run decide them (docs/composition.md, "The child run loop:
//! DispatchVp"). The glue refuses with FEATURE_UNAVAILABLE on a CPU that may not run children by
//! hv-vp's `Enumerated::runs_children` against the bootstrap processor's record (hv's
//! `mitigation::runs_children`), or whose enumeration of the state that hv switches for children
//! isn't the bootstrap processor's (hv's `world::xsave_same`). Both answers follow from CPUID, so
//! each CPU's is fixed. `Enumerations::runs_children` is the set of CPUs on which both checks
//! pass, which boot's record takes as its own (hv-partition's `Boot::runs_children`), and the
//! proofs show that the model's set is then exactly the CPUs that run guests and pass both
//! (`proofs::lemma_child_cpus`), and that the model refuses DispatchVp on such a CPU exactly where
//! a check fails (`proofs::lemma_unavailable`). The glue's calls of the checks stay trusted
//! (docs/TRUSTED.md, hv's DispatchVp glue).

use hv_partition::partition::boot::Boot;
use hv_spec::prim::CpuId;
use vstd::prelude::*;

use crate::mitigation::Enumerated;

pub mod proofs;

verus! {

/// What hv's glue checks of each CPU before it runs a child there, by CPU index: the CPU's record of
/// what it enumerates of speculation (hv's `mitigation::enumerated`), and its enumeration of the
/// state that hv switches for children, for which `X` stands (hv's `world::XsaveId`: the checks
/// only compare two of them). `boot` is the bootstrap processor's index, whose record and
/// enumeration the others' are checked against (hv's `mitigation::BOOT` and `world::Xsave::id`).
pub struct Enumerations<X> {
    pub mitigations: Map<CpuId, Enumerated>,
    pub xsave: Map<CpuId, X>,
    pub boot: CpuId,
}

impl<X> Enumerations<X> {
    /// Whether the glue's checks pass on CPU `c`: the CPU may run children against the boot CPU's
    /// record (`Enumerated::runs_children`), and enumerates the state that hv switches for
    /// children as the boot CPU does. Both CPUs must have both enumerations, so that no check
    /// compares values outside the maps.
    pub open spec fn passes(self, c: CpuId) -> bool {
        &&& self.mitigations.contains_key(c)
        &&& self.xsave.contains_key(c)
        &&& self.mitigations.contains_key(self.boot)
        &&& self.xsave.contains_key(self.boot)
        &&& self.mitigations[c].runs_children(self.mitigations[self.boot])
        &&& self.xsave[c] == self.xsave[self.boot]
    }

    /// The CPUs on which the glue's checks pass.
    pub open spec fn runs_children(self) -> Set<CpuId> {
        self.mitigations.dom().filter(|c: CpuId| self.passes(c))
    }

    /// Boot's record `b` takes its CPUs that can run children from these enumerations.
    pub open spec fn of(self, b: Boot) -> bool {
        b.runs_children == self.runs_children()
    }
}

} // verus!
