// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Why the boot steps keep hv's ranges hv's, and why reserved regions need no codes.

use hv_spec::prim::Frame;
use hv_spec::state::FrameState;
use vstd::prelude::*;

use super::Range;
use super::spec::{described, hv_ranges};
use crate::region::Region;
use crate::table::spec::with_range;

verus! {

/// The table that the first `n` regions describe covers the frames below `limit`.
pub(super) proof fn lemma_described_dom(regions: Seq<Region>, n: int, limit: nat)
    requires
        0 <= n <= regions.len(),
    ensures
        described(regions, n, limit).dom() == Set::<Frame>::range(0, limit),
    decreases n,
{
    if n > 0 {
        lemma_described_dom(regions, n - 1, limit);
    }
}

/// The table that the first `n` regions describe leaves frame `f` reserved if none of those
/// regions holds it.
pub(super) proof fn lemma_described_outside(regions: Seq<Region>, n: int, limit: nat, f: nat)
    requires
        0 <= n <= regions.len(),
        f < limit,
        forall|j: int| 0 <= j < n ==> !#[trigger] regions[j].contains(f),
    ensures
        described(regions, n, limit)[f] == FrameState::Reserved,
    decreases n,
{
    if n > 0 {
        assert(!regions[n - 1].contains(f));
        lemma_described_dom(regions, n - 1, limit);
        lemma_described_outside(regions, n - 1, limit, f);
    }
}

/// A reserved region changes nothing in the table that the regions before it describe: its
/// frames are reserved there already, since the regions are sorted and disjoint.
pub(super) proof fn lemma_described_reserved(regions: Seq<Region>, i: int, limit: nat)
    requires
        crate::region::spec::valid(regions, limit),
        0 <= i < regions.len(),
        regions[i].kind is Reserved,
    ensures
        described(regions, i + 1, limit) == described(regions, i, limit),
{
    let region = regions[i];
    assert(region.fits(limit));
    assert forall|f: nat| region.start <= f < region.end() implies described(regions, i, limit)[f]
        == FrameState::Reserved by {
        assert forall|j: int| 0 <= j < i implies !#[trigger] regions[j].contains(f) by {
            assert(regions[j].end() <= regions[i].start);
        }
        lemma_described_outside(regions, i, limit, f);
    }
    assert(described(regions, i + 1, limit) =~= described(regions, i, limit));
}

/// Making the frames of range `n` of `ranges` hv's, where they're in the table, keeps the first
/// `n` ranges hv's and adds range `n`.
pub(super) proof fn lemma_hv_range_added(
    before: Map<Frame, FrameState>,
    after: Map<Frame, FrameState>,
    ranges: Seq<Range>,
    n: int,
    limit: nat,
)
    requires
        0 <= n < ranges.len(),
        before.dom() == Set::<Frame>::range(0, limit),
        ranges[n].end() <= limit,
        hv_ranges(before, ranges, n),
        after == with_range(before, ranges[n].start as nat, ranges[n].end(), FrameState::Hv),
    ensures
        hv_ranges(after, ranges, n + 1),
{
    assert forall|i: int, f: nat|
        #![trigger ranges[i], after[f]]
        0 <= i < n + 1 && ranges[i].start <= f < ranges[i].end() implies after.contains_key(f)
        && after[f] is Hv by {
        if i < n {
            assert(before.contains_key(f) && before[f] is Hv);
        }
    }
}

/// Giving the frames of `range` owner `v` keeps the first `n` ranges of `ranges` hv's, if `v` is
/// hv or no frame of `range` was hv's.
pub(super) proof fn lemma_hv_ranges_kept(
    before: Map<Frame, FrameState>,
    after: Map<Frame, FrameState>,
    range: Range,
    v: FrameState,
    ranges: Seq<Range>,
    n: int,
)
    requires
        hv_ranges(before, ranges, n),
        after == with_range(before, range.start as nat, range.end(), v),
        v is Hv || forall|f: nat| range.start <= f < range.end() ==> !(#[trigger] before[f] is Hv),
    ensures
        hv_ranges(after, ranges, n),
{
    assert forall|i: int, f: nat|
        #![trigger ranges[i], after[f]]
        0 <= i < n && ranges[i].start <= f < ranges[i].end() implies after.contains_key(f)
        && after[f] is Hv by {
        assert(before.contains_key(f) && before[f] is Hv);
    }
}

} // verus!
