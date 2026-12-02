// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The layouts that hv's tables can map.

use vstd::prelude::*;

use super::*;

verus! {

/// The bytes that `pages` 4 KiB pages take.
pub open spec fn size(pages: u64) -> nat {
    (pages * 0x1000) as nat
}

/// The end of the physical memory that the processor can address: 2^MAXPHYADDR.
pub open spec fn max_phys(caps: Caps) -> u64 {
    1u64 << caps.maxphyaddr
}

/// Whether hv supports `caps`: a MAXPHYADDR from 13 to 52 bits.
pub open spec fn caps_ok(caps: Caps) -> bool {
    13 <= caps.maxphyaddr <= 52
}

/// Whether the 4 KiB pages from `a`, `a_pages` of them, and those from `b` are disjoint.
pub open spec fn apart(a: u64, a_pages: u64, b: u64, b_pages: u64) -> bool {
    a + size(a_pages) <= b || b + size(b_pages) <= a
}

/// Whether hv's tables can map `s`, onto frames below `max`: its addresses are aligned, it has
/// pages, they lie in one half of the canonical addresses and outside the direct map, and its
/// frames end by `max`.
pub open spec fn segment_ok(s: Segment, max: u64) -> bool {
    &&& s.virt % 0x1000 == 0
    &&& s.phys % 0x1000 == 0
    &&& s.pages > 0
    &&& {
        ||| s.virt + size(s.pages) <= 0x8000_0000_0000
        ||| DIRECT_END <= s.virt && s.virt + size(s.pages) <= 0x1_0000_0000_0000_0000
    }
    &&& s.phys + size(s.pages) <= max
}

/// Whether hv's direct map can cover `r`, frames below `max`: its address is aligned, it has
/// frames, and they end by `max` and by the end of the direct map.
pub open spec fn range_ok(r: Range, max: u64) -> bool {
    &&& r.phys % 0x1000 == 0
    &&& r.pages > 0
    &&& r.phys + size(r.pages) <= max
    &&& r.phys + size(r.pages) <= DIRECT_END - DIRECT_BASE
}

/// Whether range `r` ends where range `next` may start, at the earliest.
pub open spec fn sorted(r: Range, next: Range) -> bool {
    r.phys + size(r.pages) <= next.phys
}

/// Whether hv's tables can map a layout with `segments` and the direct map's ranges `direct` on a
/// processor with `caps`: every segment and range can be mapped, no two segments overlap, and the
/// ranges are sorted and disjoint.
pub open spec fn valid(segments: Seq<Segment>, direct: Seq<Range>, caps: Caps) -> bool {
    &&& caps_ok(caps)
    &&& forall|i: int|
        0 <= i < segments.len() ==> segment_ok(#[trigger] segments[i], max_phys(caps))
    &&& forall|i: int, j: int|
        #![trigger segments[i], segments[j]]
        0 <= i < j < segments.len() ==> apart(
            segments[i].virt,
            segments[i].pages,
            segments[j].virt,
            segments[j].pages,
        )
    &&& forall|k: int| 0 <= k < direct.len() ==> range_ok(#[trigger] direct[k], max_phys(caps))
    &&& forall|k: int| 0 < k < direct.len() ==> sorted(direct[k - 1], #[trigger] direct[k])
}

/// An address is 4 KiB aligned when its low 12 bits are clear.
pub proof fn lemma_aligned(x: u64)
    ensures
        (x & 0xfff == 0) == (x % 0x1000 == 0),
{
    assert((x & 0xfff == 0) == (x % 0x1000 == 0)) by (bit_vector);
}

} // verus!
