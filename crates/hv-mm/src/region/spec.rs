// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::Region;

verus! {

impl Region {
    /// The frame after the region's last one.
    pub open spec fn end(self) -> nat {
        (self.start + self.pages) as nat
    }

    /// The region holds frame `frame`.
    pub open spec fn contains(self, frame: nat) -> bool {
        self.start <= frame < self.end()
    }

    /// The region is nonempty and ends at or below `limit`.
    pub open spec fn fits(self, limit: nat) -> bool {
        self.pages > 0 && self.end() <= limit
    }
}

/// Every region fits below `limit`, and the regions are sorted by address and disjoint.
pub open spec fn valid(regions: Seq<Region>, limit: nat) -> bool {
    &&& forall|i: int| 0 <= i < regions.len() ==> #[trigger] regions[i].fits(limit)
    &&& forall|i: int, j: int|
        #![trigger regions[i], regions[j]]
        0 <= i < j < regions.len() ==> regions[i].end() <= regions[j].start
}

} // verus!
