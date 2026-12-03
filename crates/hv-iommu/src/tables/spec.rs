// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The tables' entries, and how physical memory holds them.

use hv_hwspec::addr::PhysMem;
use vstd::prelude::*;

use super::*;

verus! {

/// The table `frame`, of 512 8-byte words, holds 256 copies of the 16-byte entry `e`.
pub open spec fn holds(frame: Seq<u64>, e: Entry128) -> bool {
    &&& frame.len() == 512
    &&& forall|j: int| 0 <= j < 256 ==> #[trigger] frame[2 * j] == e.lo && frame[2 * j + 1] == e.hi
}

/// Physical memory `pm`, as hardware reads it, holds the tables in `mem`: word `i` of the table
/// at `t` is the 8 bytes at `t + 8 * i`. hv-paging's walks use the same relation.
pub open spec fn agrees(pm: PhysMem, mem: Map<u64, Seq<u64>>) -> bool {
    forall|t: u64, i: u64|
        #![trigger mem[t][i as int]]
        mem.contains_key(t) && i < 512 ==> pm(t | (i << 3)) == mem[t][i as int]
}

/// `after` has every table of `before` but the one at `frame` unchanged.
pub open spec fn kept(before: Map<u64, Seq<u64>>, after: Map<u64, Seq<u64>>, frame: u64) -> bool {
    forall|g: u64| g != frame && #[trigger] before.contains_key(g) ==> after[g] == before[g]
}

} // verus!
