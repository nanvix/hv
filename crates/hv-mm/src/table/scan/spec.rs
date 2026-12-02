// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use crate::table::build::Range;

verus! {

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
