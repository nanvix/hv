// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::Frame;
use hv_spec::state::FrameState;
use vstd::prelude::*;

use super::*;
use crate::table::spec::with_range;

verus! {

/// The owner at boot of a frame of kind `kind`.
pub open spec fn kind_state(kind: RegionKind) -> FrameState {
    match kind {
        RegionKind::Ram => FrameState::Root,
        RegionKind::Hv => FrameState::Hv,
        RegionKind::Reserved => FrameState::Reserved,
    }
}

/// Every frame is hv's, the root's, or reserved, as in hv-spec's initial states: the table before
/// hv allocates anything.
pub open spec fn booting(m: Map<Frame, FrameState>) -> bool {
    forall|f: Frame| #[trigger] m.contains_key(f) ==> m[f] is Hv || m[f] is Root || m[f] is Reserved
}

/// The frame table, over the frames below `limit`, that the first `n` regions describe.
pub open spec fn described(regions: Seq<Region>, n: int, limit: nat) -> Map<Frame, FrameState>
    decreases n,
{
    if n <= 0 {
        Map::new(Set::range(0, limit), |f: Frame| FrameState::Reserved)
    } else {
        let region = regions[n - 1];
        with_range(
            described(regions, n - 1, limit),
            region.start as nat,
            region.end(),
            kind_state(region.kind),
        )
    }
}

/// The frame table that the memory map `regions` describes: every frame of a region has its
/// kind's owner, and every other frame below `limit` is reserved.
pub open spec fn initial(regions: Seq<Region>, limit: nat) -> Map<Frame, FrameState> {
    described(regions, regions.len() as int, limit)
}

impl Range {
    /// The frame after the range's last one.
    pub open spec fn end(self) -> nat {
        (self.start + self.pages) as nat
    }
}

/// `m` with the frames of every range in `ranges` mapped to `v`.
pub open spec fn with_ranges(m: Map<Frame, FrameState>, ranges: Seq<Range>, v: FrameState) -> Map<
    Frame,
    FrameState,
>
    decreases ranges.len(),
{
    if ranges.len() == 0 {
        m
    } else {
        let last = ranges.last();
        with_range(with_ranges(m, ranges.drop_last(), v), last.start as nat, last.end(), v)
    }
}

/// Frame `f` lies in one of `ranges`.
pub open spec fn covered(ranges: Seq<Range>, f: nat) -> bool {
    exists|i: int| 0 <= i < ranges.len() && ranges[i].start <= f < #[trigger] ranges[i].end()
}

/// The table that hv boots with: the one that the memory map `regions` describes below `limit`,
/// with `hv`, the memory that hv keeps for itself, made hv's, the `firmware` ranges reserved, and
/// the `kept` MMIO made hv's, in that order.
pub open spec fn booted(
    regions: Seq<Region>,
    limit: nat,
    hv: Seq<Range>,
    firmware: Seq<Range>,
    kept: Seq<Range>,
) -> Map<Frame, FrameState> {
    with_ranges(
        with_ranges(
            with_ranges(initial(regions, limit), hv, FrameState::Hv),
            firmware,
            FrameState::Reserved,
        ),
        kept,
        FrameState::Hv,
    )
}

/// The frames of the first `n` ranges in `ranges` are in `m`, and hv's.
pub open spec fn hv_ranges(m: Map<Frame, FrameState>, ranges: Seq<Range>, n: int) -> bool {
    forall|i: int, f: nat|
        #![trigger ranges[i], m[f]]
        0 <= i < n && ranges[i].start <= f < ranges[i].end() ==> m.contains_key(f) && m[f] is Hv
}

} // verus!
