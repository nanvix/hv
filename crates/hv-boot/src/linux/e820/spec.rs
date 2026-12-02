// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What an e820 map is, when two maps describe the same memory, and how the boot parameters and
//! `setup_data` hold a map.

use vstd::prelude::*;

use super::{
    ENTRY_SIZE, Kind, Region, SETUP_E820_EXT, SETUP_HEADER_SIZE, ZEROPAGE_COUNT, ZEROPAGE_ENTRIES,
    ZEROPAGE_TABLE,
};
use crate::bytes::spec::{le_u32, le_u64};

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

/// The e820 entry at `off` in `s` describes `r`: its address, its size, and its type.
pub open spec fn entry(s: Seq<u8>, off: int, r: Region) -> bool {
    &&& le_u64(s, off) == r.start
    &&& le_u64(s, off + 8) as int == r.end - r.start
    &&& le_u32(s, off + 16) == code(r.kind)
}

/// The boot parameters `new` are `old` except for the number of entries and the first `count`
/// entries.
pub open spec fn zeropage_unchanged(old: Seq<u8>, new: Seq<u8>, count: int) -> bool {
    &&& new.len() == old.len()
    &&& forall|i: int|
        0 <= i < old.len() && i != ZEROPAGE_COUNT && !(ZEROPAGE_TABLE <= i < ZEROPAGE_TABLE + count
            * ENTRY_SIZE) ==> #[trigger] new[i] == old[i]
}

/// The size of the `SETUP_E820_EXT` node for a map of `len` entries.
pub open spec fn ext_size(len: int) -> int {
    SETUP_HEADER_SIZE + (len - ZEROPAGE_ENTRIES) * ENTRY_SIZE
}

/// `s` holds, at `off`, the `SETUP_E820_EXT` node of `map`: a header with no next node, the type,
/// and the length of the data, then the entries past the boot parameters' ones.
pub open spec fn ext(s: Seq<u8>, off: int, map: Seq<Region>) -> bool {
    &&& le_u64(s, off) == 0
    &&& le_u32(s, off + 8) == SETUP_E820_EXT
    &&& le_u32(s, off + 12) as int == (map.len() - ZEROPAGE_ENTRIES) * ENTRY_SIZE
    &&& forall|j: int|
        ZEROPAGE_ENTRIES <= j < map.len() ==> #[trigger] entry(
            s,
            off + SETUP_HEADER_SIZE + (j - ZEROPAGE_ENTRIES) * ENTRY_SIZE,
            map[j],
        )
}

} // verus!
