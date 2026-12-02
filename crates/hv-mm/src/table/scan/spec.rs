// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::Frame;
use hv_spec::state::FrameState;
use vstd::prelude::*;

use crate::table::build::Range;

verus! {

/// The number of frames below `n` that `m` gives owner `st`.
pub open spec fn count(m: Map<Frame, FrameState>, st: FrameState, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        count(m, st, (n - 1) as nat) + if m[(n - 1) as nat] == st {
            1nat
        } else {
            0nat
        }
    }
}

/// Frame `f` lies in one of `ranges`.
pub open spec fn covers(ranges: Seq<Range>, f: nat) -> bool {
    exists|i: int|
        #![trigger ranges[i]]
        0 <= i < ranges.len() && ranges[i].start <= f < ranges[i].end()
}

/// The ranges are nonempty, sorted, disjoint, and below frame `bound`.
pub open spec fn sorted(ranges: Seq<Range>, bound: nat) -> bool {
    &&& forall|i: int|
        #![trigger ranges[i]]
        0 <= i < ranges.len() ==> ranges[i].start < ranges[i].end() <= bound
    &&& forall|i: int, j: int|
        #![trigger ranges[i], ranges[j]]
        0 <= i < j < ranges.len() ==> ranges[i].end() <= ranges[j].start
}

} // verus!
