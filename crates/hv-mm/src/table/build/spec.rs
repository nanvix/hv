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

} // verus!
