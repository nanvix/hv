// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the region list is: the memory map's descriptors, sorted by address.

use vstd::prelude::*;

use super::Region;
use crate::map::Descriptor;
use crate::map::spec::{count, descriptor, kind, shaped};

verus! {

impl Region {
    /// The frame after the region's last one.
    pub open spec fn end(self) -> nat {
        (self.start + self.pages) as nat
    }
}

/// The region that `d` describes.
pub open spec fn region(d: Descriptor) -> Region {
    Region { start: d.first() as u64, pages: d.pages, kind: kind(d.memory_type) }
}

/// `map` is a whole number of descriptors, which are nonempty and pairwise disjoint, as in a
/// valid map.
pub open spec fn tiles(map: Seq<u8>, size: nat) -> bool {
    &&& shaped(map, size)
    &&& separate(map, size)
}

/// The descriptors of `map` are nonempty and pairwise disjoint. Opaque, so that only the proofs
/// that compare descriptors instantiate its pairs.
#[verifier::opaque]
pub open spec fn separate(map: Seq<u8>, size: nat) -> bool {
    &&& forall|i: int| 0 <= i < count(map, size) ==> #[trigger] descriptor(map, size, i).pages > 0
    &&& forall|i: int, j: int|
        #![trigger descriptor(map, size, i), descriptor(map, size, j)]
        0 <= i < j < count(map, size) ==> descriptor(map, size, i).disjoint(
            descriptor(map, size, j),
        )
}

/// The first `k` entries of `regions` are the regions of the descriptors of `map`, sorted by
/// address. Opaque, as are `described` and `covered`: together, their quantifiers and a list of
/// regions that come from descriptors instantiate each other without end.
#[verifier::opaque]
pub open spec fn sorted(map: Seq<u8>, size: nat, regions: Seq<Region>, k: int) -> bool {
    &&& described(map, size, regions, k)
    &&& covered(map, size, regions, k)
    &&& ordered(regions, k)
}

/// Each of the first `k` entries of `regions` is the region of a descriptor of `map`.
#[verifier::opaque]
pub open spec fn described(map: Seq<u8>, size: nat, regions: Seq<Region>, k: int) -> bool {
    forall|a: int|
        #![trigger regions[a]]
        0 <= a < k ==> exists|i: int|
            #![trigger descriptor(map, size, i)]
            0 <= i < count(map, size) && regions[a] == region(descriptor(map, size, i))
}

/// The region of each descriptor of `map` is among the first `k` entries of `regions`.
#[verifier::opaque]
pub open spec fn covered(map: Seq<u8>, size: nat, regions: Seq<Region>, k: int) -> bool {
    forall|i: int|
        #![trigger descriptor(map, size, i)]
        0 <= i < count(map, size) ==> exists|a: int|
            #![trigger regions[a]]
            0 <= a < k && regions[a] == region(descriptor(map, size, i))
}

/// Each of the first `k` entries of `regions` ends before the next one starts.
pub open spec fn ordered(regions: Seq<Region>, k: int) -> bool {
    forall|a: int, b: int|
        #![trigger regions[a], regions[b]]
        0 <= a < b < k ==> regions[a].end() <= regions[b].start
}

} // verus!
