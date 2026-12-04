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

/// A walk reads at most one word that holds 0: such a word holds no present entry, and the walk
/// goes on only past present entries.
pub proof fn lemma_walk_from_reads_zero(
    mem: PhysMem,
    reserved: spec_fn(u64, nat) -> bool,
    la: u64,
    level: nat,
    table: u64,
    a: u64,
    b: u64,
)
    requires
        walk_from_reads(mem, reserved, la, level, table, a),
        walk_from_reads(mem, reserved, la, level, table, b),
        mem(a) == 0,
        mem(b) == 0,
    ensures
        a == b,
    decreases level,
{
    let addr = entry_addr(table, la, level);
    assert(0u64 & (1u64 << 0u64) == 0u64) by (bit_vector);
    if a != addr && b != addr {
        let next = mem(addr) & mask(51, 12);
        lemma_walk_from_reads_zero(mem, reserved, la, (level - 1) as nat, next, a, b);
    }
}

} // verus!
