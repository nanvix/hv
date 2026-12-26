// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Why the boot steps keep hv's ranges hv's, and why reserved regions need no codes.

use hv_spec::prim::Frame;
use hv_spec::state::FrameState;
use vstd::prelude::*;

use super::Range;
use super::spec::{covered, described, hv_ranges, with_ranges};
use crate::region::Region;
use crate::table::scan::proofs::lemma_count_run;
use crate::table::scan::spec::count;
use crate::table::spec::with_range;

verus! {

/// A table whose frames below `limit` are all reserved counts none as hv's or the root's, as a
/// new table starts.
pub(super) proof fn lemma_none_counted(m: Map<Frame, FrameState>, limit: nat)
    requires
        forall|f: nat| f < limit ==> #[trigger] m[f] == FrameState::Reserved,
    ensures
        count(m, FrameState::Hv, limit) == 0,
        count(m, FrameState::Root, limit) == 0,
{
    lemma_count_run(m, FrameState::Hv, FrameState::Reserved, 0, limit);
    lemma_count_run(m, FrameState::Root, FrameState::Reserved, 0, limit);
}

/// The table that the first `n` regions describe covers the frames below `limit`.
pub(crate) proof fn lemma_described_dom(regions: Seq<Region>, n: int, limit: nat)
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

/// A frame that the first `n` regions make the root's lies in one of them, which is RAM.
pub(crate) proof fn lemma_described_root(regions: Seq<Region>, n: int, limit: nat, f: nat)
    requires
        0 <= n <= regions.len(),
        f < limit,
        described(regions, n, limit)[f] is Root,
    ensures
        exists|j: int| 0 <= j < n && #[trigger] regions[j].contains(f) && regions[j].kind is Ram,
    decreases n,
{
    if n > 0 {
        lemma_described_dom(regions, n - 1, limit);
        if regions[n - 1].contains(f) {
            assert(regions[n - 1].kind is Ram);
        } else {
            lemma_described_root(regions, n - 1, limit, f);
            let j = choose|j: int|
                0 <= j < n - 1 && #[trigger] regions[j].contains(f) && regions[j].kind is Ram;
            assert(regions[j].contains(f));
        }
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

/// The first `n` regions describe the same table without the ones after them.
pub(crate) proof fn lemma_described_take(regions: Seq<Region>, k: int, n: int, limit: nat)
    requires
        0 <= k <= n <= regions.len(),
    ensures
        described(regions.take(n), k, limit) == described(regions, k, limit),
    decreases k,
{
    if k > 0 {
        lemma_described_take(regions, k - 1, n, limit);
        assert(regions.take(n)[k - 1] == regions[k - 1]);
    }
}

/// Reserved regions from `n` on change nothing in the table that the regions before them describe,
/// even where they reach past its end: the frames of theirs that it has are reserved there already,
/// since the regions are sorted and disjoint.
pub(crate) proof fn lemma_described_rest(regions: Seq<Region>, n: int, m: int, limit: nat)
    requires
        0 <= n <= m <= regions.len(),
        forall|i: int, j: int|
            #![trigger regions[i], regions[j]]
            0 <= i < j < regions.len() ==> regions[i].end() <= regions[j].start,
        forall|i: int| n <= i < m ==> (#[trigger] regions[i]).kind is Reserved,
    ensures
        described(regions, m, limit) == described(regions, n, limit),
    decreases m,
{
    if n < m {
        lemma_described_rest(regions, n, m - 1, limit);
        let region = regions[m - 1];
        let before = described(regions, m - 1, limit);
        lemma_described_dom(regions, m - 1, limit);
        assert forall|f: nat| region.start <= f < region.end() && f < limit implies before[f]
            == FrameState::Reserved by {
            assert forall|j: int| 0 <= j < m - 1 implies !#[trigger] regions[j].contains(f) by {
                assert(regions[j].end() <= regions[m - 1].start);
            }
            lemma_described_outside(regions, m - 1, limit, f);
        }
        assert(region.kind is Reserved);
        assert(described(regions, m, limit) =~= before);
    }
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

/// Giving the frames of `ranges` owner `v` gives `f` that owner if a range holds it, and leaves
/// it as it was otherwise.
pub(crate) proof fn lemma_with_ranges(
    m: Map<Frame, FrameState>,
    ranges: Seq<Range>,
    v: FrameState,
    f: Frame,
)
    requires
        m.contains_key(f),
    ensures
        with_ranges(m, ranges, v).contains_key(f),
        with_ranges(m, ranges, v)[f] == if covered(ranges, f) {
            v
        } else {
            m[f]
        },
    decreases ranges.len(),
{
    if ranges.len() > 0 {
        let rest = ranges.drop_last();
        lemma_with_ranges(m, rest, v, f);
        if covered(ranges, f) && !covered(rest, f) {
            let i = choose|i: int|
                0 <= i < ranges.len() && ranges[i].start <= f < #[trigger] ranges[i].end();
            if i < rest.len() {
                assert(rest[i] == ranges[i]);
            }
        }
        if covered(rest, f) {
            let i = choose|i: int|
                0 <= i < rest.len() && rest[i].start <= f < #[trigger] rest[i].end();
            assert(ranges[i] == rest[i]);
        }
    }
}

/// Giving the frames of `ranges` an owner keeps the frames.
pub(crate) proof fn lemma_with_ranges_dom(
    m: Map<Frame, FrameState>,
    ranges: Seq<Range>,
    v: FrameState,
)
    ensures
        with_ranges(m, ranges, v).dom() == m.dom(),
    decreases ranges.len(),
{
    if ranges.len() > 0 {
        lemma_with_ranges_dom(m, ranges.drop_last(), v);
    }
}

} // verus!
