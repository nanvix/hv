// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The entries that a walk through 4-KByte tables of 512 8-byte entries reads.
//!
//! The definitions here and in the paging modes' `proofs` modules name the words that each walk
//! reads; they're derived from the walks, not models of their own.

use vstd::prelude::*;

use super::*;
use crate::addr::PhysMem;
use crate::bits::*;
use crate::paging::is_leaf;

verus! {

/// Whether the walk of `la` that continues in the table at `table`, at `level`, reads the entry
/// at `gpa`, where `reserved(entry, level)` is whether a present entry sets a reserved bit.
pub open spec fn walk_from_reads(
    mem: PhysMem,
    reserved: spec_fn(u64, nat) -> bool,
    la: u64,
    level: nat,
    table: u64,
    gpa: u64,
) -> bool
    decreases level,
{
    let addr = entry_addr(table, la, level);
    let entry = mem(addr);
    &&& level > 0
    &&& addr == gpa || (bit(entry, 0) && !reserved(entry, level) && !is_leaf(entry, level)
        && walk_from_reads(mem, reserved, la, (level - 1) as nat, entry & mask(51, 12), gpa))
}

} // verus!
