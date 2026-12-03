// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: memory that holds the tables holds hv's entries where units read them.

use crate::context::Entry128;
use crate::context::spec::copies;
use hv_hwspec::addr::PhysMem;
use vstd::prelude::*;

use super::spec::*;

verus! {

/// A table that holds 256 copies of `e`, in memory that `pm` agrees with, has them where a
/// unit reads 16-byte entries.
pub proof fn lemma_copies(pm: PhysMem, mem: Map<u64, Seq<u64>>, table: u64, e: Entry128)
    requires
        agrees(pm, mem),
        mem.contains_key(table),
        table & 0xfff == 0,
        holds(mem[table], e),
    ensures
        copies(pm, table, e),
{
    assert forall|i: u64| i < 256 implies #[trigger] pm((table + 16 * i) as u64) == e.lo && pm(
        (table + 16 * i + 8) as u64,
    ) == e.hi by {
        let lo: u64 = (2 * i) as u64;
        let hi: u64 = (2 * i + 1) as u64;
        assert(mem[table][2 * (i as int)] == e.lo);
        assert(mem[table][lo as int] == e.lo && mem[table][hi as int] == e.hi);
        assert(table | (lo << 3u64) == (table + 16 * i) as u64 && table | (hi << 3u64) == (table
            + 16 * i + 8) as u64) by (bit_vector)
            requires
                table & 0xfff == 0,
                i < 256,
                lo == 2 * i,
                hi == 2 * i + 1,
        ;
    }
}

/// An address below `limit`, at most 2^`haw`, sets no bit at or above `haw`.
pub proof fn lemma_below(x: u64, limit: u64, haw: u64)
    requires
        x < limit,
        limit <= 1u64 << haw,
        haw <= 52,
    ensures
        x >> haw == 0,
{
    assert(x >> haw == 0) by (bit_vector)
        requires
            x < limit,
            limit <= 1u64 << haw,
            haw <= 52,
    ;
}

/// A 4-KByte-aligned address has its low 12 bits clear.
pub proof fn lemma_aligned(f: u64)
    requires
        f % 0x1000 == 0,
    ensures
        f & 0xfff == 0,
{
    assert(f & 0xfff == 0) by (bit_vector)
        requires
            f % 0x1000 == 0,
    ;
}

/// An address whose low 12 bits are clear is 4-KByte aligned.
pub proof fn lemma_multiple(f: u64)
    requires
        f & 0xfff == 0,
    ensures
        f % 0x1000 == 0,
{
    assert(f % 0x1000 == 0) by (bit_vector)
        requires
            f & 0xfff == 0,
    ;
}

} // verus!
