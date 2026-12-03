// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The runs of frames that the root's identity EPT can map, and what it maps.

use vstd::prelude::*;

use super::*;
use hv_paging::ept::Attrs;
use hv_paging::table::Leaf;
use hv_paging::table::spec::{low, translates};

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

/// The highest level of the root's EPT whose entries map pages: 1 GiB pages if the processor has
/// them and 2 MiB ones, 2 MiB pages if it has those.
pub open spec fn max_leaf(caps: Caps) -> u64 {
    if caps.page_2m && caps.page_1g {
        3
    } else if caps.page_2m {
        2
    } else {
        1
    }
}

/// The attributes of the root's mappings with memory type `memtype`: readable, writable, and
/// executable, with IPAT clear.
pub open spec fn attrs(memtype: u8) -> Attrs {
    Attrs { read: true, write: true, execute: true, memtype, ipat: false }
}

/// Whether `gpa` is the address of one of the frames of `r`.
pub open spec fn in_run(r: Run, gpa: u64) -> bool {
    r.start <= gpa < r.start + size(r.pages)
}

/// Whether `view`, the view of the root's EPT, maps the frames of `runs` and nothing else: each
/// guest-physical address of a run's frame onto itself, with the run's attributes, and no other
/// address below `GPA_END`.
pub open spec fn identity(view: spec_fn(u64) -> Option<Leaf<Attrs>>, runs: Seq<Run>) -> bool {
    &&& forall|k: int, gpa: u64|
        #![trigger runs[k], view(gpa)]
        0 <= k < runs.len() && in_run(runs[k], gpa) ==> translates(
            view(gpa),
            gpa,
            gpa as int,
            attrs(runs[k].memtype),
        )
    &&& forall|gpa: u64|
        #![trigger view(gpa)]
        gpa < GPA_END && (forall|k: int| 0 <= k < runs.len() ==> !in_run(#[trigger] runs[k], gpa))
            ==> view(gpa) is None
}

/// Whether the walked bits of `x` fall in those of the `pages` frames from `start`.
pub open spec fn in_low(start: u64, pages: u64, x: u64) -> bool {
    low(start) <= low(x) < low(start) + size(pages)
}

/// Whether the walked bits of `x` fall in those of one of the first `k` runs.
pub open spec fn covered(runs: Seq<Run>, k: int, x: u64) -> bool {
    exists|c: int| #![trigger runs[c]] 0 <= c < k && in_low(runs[c].start, runs[c].pages, x)
}

/// `identity` for the first `k` runs, in terms of the walked bits of addresses: what `build`
/// keeps as it maps the runs one after the other.
pub open spec fn mapped(view: spec_fn(u64) -> Option<Leaf<Attrs>>, runs: Seq<Run>, k: int) -> bool {
    &&& forall|c: int, x: u64|
        #![trigger runs[c], view(x)]
        0 <= c < k && in_low(runs[c].start, runs[c].pages, x) ==> translates(
            view(x),
            x,
            runs[c].start + (low(x) - low(runs[c].start)),
            attrs(runs[c].memtype),
        )
    &&& forall|x: u64| #![trigger view(x)] !covered(runs, k, x) ==> view(x) is None
}

/// An address is 4 KiB aligned when its low 12 bits are clear.
pub proof fn lemma_aligned(x: u64)
    ensures
        (x & 0xfff == 0) == (x % 0x1000 == 0),
{
    assert((x & 0xfff == 0) == (x % 0x1000 == 0)) by (bit_vector);
}

} // verus!
