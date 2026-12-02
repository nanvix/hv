// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The runs of frames that the root's identity EPT can map.

use vstd::prelude::*;

use super::*;

verus! {

/// The bytes that `pages` 4 KiB pages take.
pub open spec fn size(pages: u64) -> nat {
    (pages * 0x1000) as nat
}

/// Whether hv supports `caps`: a MAXPHYADDR from 13 to 52 bits.
pub open spec fn caps_ok(caps: Caps) -> bool {
    13 <= caps.maxphyaddr <= 52
}

/// The end of the frames that the root's EPT maps, and that hold its tables: 2^MAXPHYADDR, but
/// no more than [`GPA_END`], where 4-level EPT stops.
pub open spec fn max_phys(caps: Caps) -> u64 {
    if caps.maxphyaddr >= 48 {
        GPA_END
    } else {
        1u64 << caps.maxphyaddr
    }
}

/// Whether `t` is an EPT memory type: UC (0), WC (1), WT (4), WP (5), or WB (6).
pub open spec fn memtype_ok(t: u8) -> bool {
    t == 0 || t == 1 || t == 4 || t == 5 || t == 6
}

/// Whether the root's EPT can map `r`, with frames below `max`: its address is aligned, it has
/// frames, they end by `max`, and its memory type is one that EPT defines.
pub open spec fn run_ok(r: Run, max: u64) -> bool {
    &&& r.start % 0x1000 == 0
    &&& r.pages > 0
    &&& r.start + size(r.pages) <= max
    &&& memtype_ok(r.memtype)
}

/// Whether run `r` ends where run `next` may start, at the earliest.
pub open spec fn sorted(r: Run, next: Run) -> bool {
    r.start + size(r.pages) <= next.start
}

/// Whether the root's EPT can map `runs` on a processor with `caps`: every run can be mapped, and
/// the runs are sorted and disjoint.
pub open spec fn valid(runs: Seq<Run>, caps: Caps) -> bool {
    &&& caps_ok(caps)
    &&& forall|k: int| 0 <= k < runs.len() ==> run_ok(#[trigger] runs[k], max_phys(caps))
    &&& forall|k: int| 0 < k < runs.len() ==> sorted(runs[k - 1], #[trigger] runs[k])
}

/// An address is 4 KiB aligned when its low 12 bits are clear.
pub proof fn lemma_aligned(x: u64)
    ensures
        (x & 0xfff == 0) == (x % 0x1000 == 0),
{
    assert((x & 0xfff == 0) == (x % 0x1000 == 0)) by (bit_vector);
}

} // verus!
