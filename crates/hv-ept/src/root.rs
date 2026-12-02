// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's identity EPT (docs/architecture/memory.md): each frame that the root may reach, at
//! its own address, readable, writable, and executable, with the memory type that the host's
//! physical-type map gives it, and IPAT clear, so that the root's PAT applies (PLAN §4.3).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The end of the guest-physical addresses that 4-level EPT translates: 256 TiB.
pub const GPA_END: u64 = 0x1_0000_0000_0000;

/// Frames that the root reaches at their own addresses, with the EPT memory type of their
/// mappings: UC (0), WC (1), WT (4), WP (5), or WB (6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Run {
    /// The address of the first frame, 4 KiB aligned.
    pub start: u64,
    /// The number of 4 KiB frames, at least 1.
    pub pages: u64,
    pub memtype: u8,
}

/// What the processor supports: the large pages of IA32_VMX_EPT_VPID_CAP, and MAXPHYADDR.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Caps {
    /// Bit 16: an EPT PDE may map a 2 MiB page.
    pub page_2m: bool,
    /// Bit 17: an EPT PDPTE may map a 1 GiB page.
    pub page_1g: bool,
    /// MAXPHYADDR (CPUID.80000008H:EAX\[7:0\]).
    pub maxphyaddr: u64,
}

/// The end of the frames that the root's EPT maps, and that hold its tables: 2^MAXPHYADDR, but
/// no more than [`GPA_END`].
fn max_phys(caps: Caps) -> (max: u64)
    requires
        spec::caps_ok(caps),
    ensures
        max == spec::max_phys(caps),
        max <= GPA_END,
{
    if caps.maxphyaddr >= 48 {
        GPA_END
    } else {
        let m = caps.maxphyaddr;
        proof {
            assert(1u64 << m <= 0x1_0000_0000_0000u64) by (bit_vector)
                requires
                    m < 48,
            ;
        }
        1u64 << m
    }
}

/// Whether the root's EPT can map `r`, below `max`.
fn run_ok(r: &Run, max: u64) -> (ok: bool)
    requires
        max <= GPA_END,
    ensures
        ok == spec::run_ok(*r, max),
{
    proof {
        spec::lemma_aligned(r.start);
    }
    if r.start & 0xfff != 0 || r.pages == 0 || r.pages > 0x10_0000_0000 {
        return false;
    }
    let memtype = r.memtype == 0 || r.memtype == 1 || r.memtype == 4 || r.memtype == 5 || r.memtype
        == 6;
    let size = r.pages * 0x1000;
    memtype && r.start < max && size <= max - r.start
}

/// Whether the root's EPT can map `runs` on a processor with `caps`: [`spec::valid`].
pub fn check(runs: &[Run], caps: Caps) -> (ok: bool)
    ensures
        ok == spec::valid(runs@, caps),
{
    if caps.maxphyaddr < 13 || caps.maxphyaddr > 52 {
        return false;
    }
    let max = max_phys(caps);
    let mut k: usize = 0;
    while k < runs.len()
        invariant
            spec::caps_ok(caps),
            max == spec::max_phys(caps),
            max <= GPA_END,
            k <= runs@.len(),
            forall|c: int| 0 <= c < k ==> spec::run_ok(#[trigger] runs@[c], max),
            forall|c: int| 0 < c < k ==> spec::sorted(runs@[c - 1], #[trigger] runs@[c]),
        decreases runs@.len() - k,
    {
        let r = &runs[k];
        if !run_ok(r, max) {
            return false;
        }
        if k > 0 {
            let p = &runs[k - 1];
            if p.start + p.pages * 0x1000 > r.start {
                return false;
            }
        }
        k += 1;
    }
    true
}

} // verus!
