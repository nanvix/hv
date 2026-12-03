// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The layouts that hv's tables can map, and what the tables map.

use vstd::prelude::*;

use hv_hwspec::paging::{Translation, WalkResult};

use super::*;
use crate::table::Leaf;
use crate::table::spec::{low, translates};
use crate::x64::Attrs;
use crate::x64::spec::rights;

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

/// Whether segment `w`, if it's writable, leaves the frames of segment `s` alone, if `s` is
/// executable: no executable frame has a writable alias.
pub open spec fn no_writable_alias(s: Segment, w: Segment) -> bool {
    s.access is ReadExecute && w.access is ReadWrite ==> apart(s.phys, s.pages, w.phys, w.pages)
}

/// Whether the direct map's range `r`, which is writable, leaves the frames of segment `s`
/// alone, if `s` is executable.
pub open spec fn no_direct_alias(s: Segment, r: Range) -> bool {
    s.access is ReadExecute ==> apart(s.phys, s.pages, r.phys, r.pages)
}

/// Whether hv's tables can map a layout with `segments` and the direct map's ranges `direct` on a
/// processor with `caps`: every segment and range can be mapped, no two segments overlap, the
/// ranges are sorted and disjoint, and no frame that an executable segment maps is writable
/// through another segment or the direct map, so W^X holds across aliases too.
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
    &&& forall|i: int, j: int|
        #![trigger segments[i], segments[j]]
        0 <= i < segments.len() && 0 <= j < segments.len() ==> no_writable_alias(
            segments[i],
            segments[j],
        )
    &&& forall|k: int| 0 <= k < direct.len() ==> range_ok(#[trigger] direct[k], max_phys(caps))
    &&& forall|k: int| 0 < k < direct.len() ==> sorted(direct[k - 1], #[trigger] direct[k])
    &&& forall|i: int, k: int|
        #![trigger segments[i], direct[k]]
        0 <= i < segments.len() && 0 <= k < direct.len() ==> no_direct_alias(segments[i], direct[k])
}

/// The attributes of hv's entries for pages with `access` and `cache`, global if `global`:
/// supervisor-only, writable only if `access` says so, and executable only if it says so.
pub open spec fn attrs(access: Access, cache: Cache, global: bool) -> Attrs {
    Attrs {
        writable: access is ReadWrite,
        user: false,
        no_execute: !(access is ReadExecute),
        global,
        pat: if cache is WriteBack {
            0
        } else {
            3
        },
    }
}

/// The attributes of hv's entries for the pages of `s`.
pub open spec fn segment_attrs(s: Segment) -> Attrs {
    attrs(s.access, s.cache, s.global)
}

/// The attributes of hv's entries for the direct map's pages of `r`: read-write, not global.
pub open spec fn range_attrs(r: Range) -> Attrs {
    attrs(Access::ReadWrite, r.cache, false)
}

/// Where the direct map has the frames of `r`.
pub open spec fn window(r: Range) -> u64 {
    (DIRECT_BASE + r.phys) as u64
}

/// Whether `va` is canonical with 4-level paging: bits 63:47 are all equal.
pub open spec fn canonical(va: u64) -> bool {
    va < 0x8000_0000_0000 || va >= 0xffff_8000_0000_0000
}

/// Whether `va` is one of the addresses of `s`.
pub open spec fn in_segment(s: Segment, va: u64) -> bool {
    s.virt <= va < s.virt + size(s.pages)
}

/// Whether `va` is where the direct map has a frame of `r`.
pub open spec fn in_range(r: Range, va: u64) -> bool {
    window(r) <= va < window(r) + size(r.pages)
}

/// Whether `view`, a view of hv's tables, maps what the layout with `segments` and the direct
/// map's ranges `direct` says, by address: each segment's pages onto its frames, the direct map's
/// pages onto the frames of its ranges, each with the attributes of hv's entries for them, and
/// no other canonical address.
pub open spec fn maps(
    view: spec_fn(u64) -> Option<Leaf<Attrs>>,
    segments: Seq<Segment>,
    direct: Seq<Range>,
) -> bool {
    &&& forall|i: int, va: u64|
        #![trigger segments[i], view(va)]
        0 <= i < segments.len() && in_segment(segments[i], va) ==> translates(
            view(va),
            va,
            segments[i].phys + (va - segments[i].virt),
            segment_attrs(segments[i]),
        )
    &&& forall|k: int, va: u64|
        #![trigger direct[k], view(va)]
        0 <= k < direct.len() && in_range(direct[k], va) ==> translates(
            view(va),
            va,
            va - DIRECT_BASE,
            range_attrs(direct[k]),
        )
    &&& forall|va: u64|
        #![trigger view(va)]
        canonical(va) && (forall|i: int|
            0 <= i < segments.len() ==> !in_segment(#[trigger] segments[i], va)) && (forall|k: int|
            0 <= k < direct.len() ==> !in_range(#[trigger] direct[k], va)) ==> view(va) is None
}

/// Whether the walked bits of `x` fall in those of the `pages` pages from `virt`.
pub open spec fn in_low(virt: u64, pages: u64, x: u64) -> bool {
    low(virt) <= low(x) < low(virt) + size(pages)
}

/// Whether hardware's translation `tr` of `va` reaches physical address `pa` with the rights, the
/// PAT entry, and the global flag of hv's entries with `attrs`.
pub open spec fn hw_translates(tr: Translation, va: u64, pa: int, attrs: Attrs) -> bool {
    &&& tr.page + tr.size.offset(va) == pa
    &&& tr.rights == rights(attrs)
    &&& tr.pat_index == attrs.pat as u64
    &&& tr.global == attrs.global
}

/// Whether `result`, what hardware's walk of hv's tables finds at the canonical address `va`, is
/// what the layout with `segments` and the direct map's ranges `direct` says: a translation onto
/// the frame of the segment or range that `va` lies in, with the attributes of hv's entries for
/// it, or no translation if it lies in none.
pub open spec fn hw_maps(
    result: WalkResult,
    segments: Seq<Segment>,
    direct: Seq<Range>,
    va: u64,
) -> bool {
    match result {
        WalkResult::Translated(tr) => {
            ||| exists|i: int|
                #![trigger segments[i]]
                0 <= i < segments.len() && in_segment(segments[i], va) && hw_translates(
                    tr,
                    va,
                    segments[i].phys + (va - segments[i].virt),
                    segment_attrs(segments[i]),
                )
            ||| exists|k: int|
                #![trigger direct[k]]
                0 <= k < direct.len() && in_range(direct[k], va) && hw_translates(
                    tr,
                    va,
                    va - DIRECT_BASE,
                    range_attrs(direct[k]),
                )
        },
        WalkResult::NotPresent => {
            &&& forall|i: int| 0 <= i < segments.len() ==> !in_segment(#[trigger] segments[i], va)
            &&& forall|k: int| 0 <= k < direct.len() ==> !in_range(#[trigger] direct[k], va)
        },
        _ => false,
    }
}

/// Whether the walked bits of `x` fall in those of one of the first `i` segments, or of the
/// direct map's pages of one of the first `k` ranges.
pub open spec fn covered(
    segments: Seq<Segment>,
    direct: Seq<Range>,
    i: int,
    k: int,
    x: u64,
) -> bool {
    ||| exists|a: int|
        #![trigger segments[a]]
        0 <= a < i && in_low(segments[a].virt, segments[a].pages, x)
    ||| exists|c: int|
        #![trigger direct[c]]
        0 <= c < k && in_low(window(direct[c]), direct[c].pages, x)
}

/// `maps` for the first `i` segments and the first `k` ranges, in terms of the walked bits of
/// addresses: what `build` keeps as it maps them one after the other.
pub open spec fn mapped(
    view: spec_fn(u64) -> Option<Leaf<Attrs>>,
    segments: Seq<Segment>,
    direct: Seq<Range>,
    i: int,
    k: int,
) -> bool {
    &&& forall|a: int, x: u64|
        #![trigger segments[a], view(x)]
        0 <= a < i && in_low(segments[a].virt, segments[a].pages, x) ==> translates(
            view(x),
            x,
            segments[a].phys + (low(x) - low(segments[a].virt)),
            segment_attrs(segments[a]),
        )
    &&& forall|c: int, x: u64|
        #![trigger direct[c], view(x)]
        0 <= c < k && in_low(window(direct[c]), direct[c].pages, x) ==> translates(
            view(x),
            x,
            direct[c].phys + (low(x) - low(window(direct[c]))),
            range_attrs(direct[c]),
        )
    &&& forall|x: u64| #![trigger view(x)] !covered(segments, direct, i, k, x) ==> view(x) is None
}

/// An address is 4 KiB aligned when its low 12 bits are clear.
pub proof fn lemma_aligned(x: u64)
    ensures
        (x & 0xfff == 0) == (x % 0x1000 == 0),
{
    assert((x & 0xfff == 0) == (x % 0x1000 == 0)) by (bit_vector);
}

} // verus!
