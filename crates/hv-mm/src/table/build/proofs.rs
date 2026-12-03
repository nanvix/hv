// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Why the boot steps keep hv's ranges hv's.

use hv_spec::prim::Frame;
use hv_spec::state::FrameState;
use vstd::prelude::*;

use super::Range;
use super::spec::hv_ranges;
use crate::table::spec::with_range;

verus! {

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
