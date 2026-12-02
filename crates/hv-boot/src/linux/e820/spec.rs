// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What an e820 map is, and when two maps describe the same memory.

use vstd::prelude::*;

use super::{Kind, Region};

verus! {

/// The number of `kind` in an e820 entry.
pub open spec fn code(kind: Kind) -> u32 {
    match kind {
        Kind::Ram => 1,
        Kind::Reserved => 2,
        Kind::Acpi => 3,
        Kind::Nvs => 4,
        Kind::Unusable => 5,
        Kind::Pmem => 7,
        Kind::SoftReserved => 0xefff_ffff,
    }
}

impl Region {
    /// The region gives the address `a` the kind `k`.
    pub open spec fn has(self, a: int, k: Kind) -> bool {
        self.start <= a < self.end && self.kind == k
    }
}

/// Every region is nonempty, and each ends at or before the next one starts.
pub open spec fn sorted(rs: Seq<Region>) -> bool {
    &&& forall|i: int| 0 <= i < rs.len() ==> #[trigger] rs[i].start < rs[i].end
    &&& forall|i: int, j: int|
        #![trigger rs[i], rs[j]]
        0 <= i < j < rs.len() ==> rs[i].end <= rs[j].start
}

/// Sorted, and no two neighbors of the same kind touch: the map with the fewest entries.
pub open spec fn canonical(rs: Seq<Region>) -> bool {
    &&& sorted(rs)
    &&& forall|i: int|
        0 <= i < rs.len() - 1 ==> #[trigger] rs[i].end < rs[i + 1].start || rs[i].kind != rs[i
            + 1].kind
}

/// The map `rs` gives the address `a` the kind `k`.
pub open spec fn has(rs: Seq<Region>, a: int, k: Kind) -> bool {
    exists|i: int| 0 <= i < rs.len() && #[trigger] rs[i].has(a, k)
}

/// The two maps give each address the same kind, or none.
pub open spec fn same(xs: Seq<Region>, ys: Seq<Region>) -> bool {
    forall|a: int, k: Kind|
        #![trigger has(xs, a, k)]
        #![trigger has(ys, a, k)]
        has(xs, a, k) == has(ys, a, k)
}

} // verus!
