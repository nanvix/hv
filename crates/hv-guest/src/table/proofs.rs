// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the layout of paging structures and the entries that walks read.

use hv_hwspec::addr::PhysMem;
use hv_hwspec::bits::*;
use hv_hwspec::paging::is_leaf;
use hv_hwspec::table::{entry_addr, table_index};
use vstd::prelude::*;

use super::spec::walk_from_reads;

verus! {

/// Entry addresses are 8-byte aligned.
pub(super) proof fn lemma_entry_aligned(table: u64, index: u64)
    ensures
        ((table & mask(51, 12)) | (index << 3)) & 7 == 0,
{
    hv_hwspec::bits::proofs::lemma_address_masks();
    assert(((table & 0x000f_ffff_ffff_f000u64) | (index << 3)) & 7 == 0) by (bit_vector);
}

/// A walk from `level` reads the entry at that level.
pub(crate) proof fn lemma_reads_entry(
    mem: PhysMem,
    reserved: spec_fn(u64, nat) -> bool,
    la: u64,
    level: nat,
    table: u64,
)
    requires
        level > 0,
    ensures
        walk_from_reads(mem, reserved, la, level, table, entry_addr(table, la, level)),
{
}

/// A walk that goes on below the entry at `level` reads only entries that the walk from `level`
/// reads.
pub(crate) proof fn lemma_reads_descend(
    mem: PhysMem,
    reserved: spec_fn(u64, nat) -> bool,
    la: u64,
    level: nat,
    table: u64,
)
    requires
        level > 0,
        bit(mem(entry_addr(table, la, level)), 0),
        !reserved(mem(entry_addr(table, la, level)), level),
        !is_leaf(mem(entry_addr(table, la, level)), level),
    ensures
        forall|gpa: u64| #[trigger]
            walk_from_reads(
                mem,
                reserved,
                la,
                (level - 1) as nat,
                mem(entry_addr(table, la, level)) & mask(51, 12),
                gpa,
            ) ==> walk_from_reads(mem, reserved, la, level, table, gpa),
{
}

/// The walk from `level` reads the entry there and, only past a present entry with no reserved
/// bit that maps no page, what the walk from the next level reads.
pub(crate) proof fn lemma_reads_step(
    mem: PhysMem,
    reserved: spec_fn(u64, nat) -> bool,
    la: u64,
    level: nat,
    table: u64,
)
    requires
        level > 0,
    ensures
        forall|gpa: u64| #[trigger]
            walk_from_reads(mem, reserved, la, level, table, gpa) ==> gpa == entry_addr(
                table,
                la,
                level,
            ) || {
                let entry = mem(entry_addr(table, la, level));
                &&& bit(entry, 0)
                &&& !reserved(entry, level)
                &&& !is_leaf(entry, level)
                &&& walk_from_reads(
                    mem,
                    reserved,
                    la,
                    (level - 1) as nat,
                    entry & mask(51, 12),
                    gpa,
                )
            },
{
}

/// Every word that a walk from `level` reads is 8-byte aligned.
pub(crate) proof fn lemma_reads_aligned(
    mem: PhysMem,
    reserved: spec_fn(u64, nat) -> bool,
    la: u64,
    level: nat,
    table: u64,
    gpa: u64,
)
    requires
        walk_from_reads(mem, reserved, la, level, table, gpa),
    ensures
        gpa & 7 == 0,
    decreases level,
{
    let addr = entry_addr(table, la, level);
    if addr == gpa {
        lemma_entry_aligned(table, table_index(la, level));
    } else {
        lemma_reads_aligned(mem, reserved, la, (level - 1) as nat, mem(addr) & mask(51, 12), gpa);
    }
}

/// A walk that read the word at `x` as 0 stopped there, since it goes on only past present
/// entries. So where `x` then holds anything, and every other word is as it was, the walk still
/// reads every word that it read.
pub(crate) proof fn lemma_reads_grow(
    m1: PhysMem,
    m2: PhysMem,
    reserved: spec_fn(u64, nat) -> bool,
    la: u64,
    level: nat,
    table: u64,
    x: u64,
    gpa: u64,
)
    requires
        walk_from_reads(m1, reserved, la, level, table, gpa),
        m1(x) == 0,
        forall|a: u64| a != x ==> #[trigger] m2(a) == m1(a),
    ensures
        walk_from_reads(m2, reserved, la, level, table, gpa),
    decreases level,
{
    let addr = entry_addr(table, la, level);
    if addr != gpa {
        if addr == x {
            assert(0u64 & (1u64 << 0u64) == 0u64) by (bit_vector);
        }
        assert(m2(addr) == m1(addr));
        lemma_reads_grow(m1, m2, reserved, la, (level - 1) as nat, m1(addr) & mask(51, 12), x, gpa);
    }
}

/// The words that the walk from `level` reads: one per level, until the walk stops.
pub(crate) open spec fn walk_from_set(
    mem: PhysMem,
    reserved: spec_fn(u64, nat) -> bool,
    la: u64,
    level: nat,
    table: u64,
) -> Set<u64>
    decreases level,
{
    if level == 0 {
        Set::empty()
    } else {
        let addr = entry_addr(table, la, level);
        let entry = mem(addr);
        let below = if bit(entry, 0) && !reserved(entry, level) && !is_leaf(entry, level) {
            walk_from_set(mem, reserved, la, (level - 1) as nat, entry & mask(51, 12))
        } else {
            Set::empty()
        };
        below.insert(addr)
    }
}

/// The walk from `level` reads at most `level` words: those of `walk_from_set`.
pub(crate) proof fn lemma_walk_from_set(
    mem: PhysMem,
    reserved: spec_fn(u64, nat) -> bool,
    la: u64,
    level: nat,
    table: u64,
)
    ensures
        walk_from_set(mem, reserved, la, level, table).len() <= level,
        forall|gpa: u64| #[trigger]
            walk_from_reads(mem, reserved, la, level, table, gpa) ==> walk_from_set(
                mem,
                reserved,
                la,
                level,
                table,
            ).contains(gpa),
    decreases level,
{
    broadcast use vstd::set::lemma_set_empty_len;
    broadcast use vstd::set::group_set_lemmas;

    if level > 0 {
        let addr = entry_addr(table, la, level);
        let entry = mem(addr);
        let next = entry & mask(51, 12);
        lemma_walk_from_set(mem, reserved, la, (level - 1) as nat, next);
        let below = if bit(entry, 0) && !reserved(entry, level) && !is_leaf(entry, level) {
            walk_from_set(mem, reserved, la, (level - 1) as nat, next)
        } else {
            Set::empty()
        };
        assert(walk_from_set(mem, reserved, la, level, table) == below.insert(addr));
        vstd::set::lemma_set_insert_len(below, addr);
        assert forall|gpa: u64| #[trigger]
            walk_from_reads(mem, reserved, la, level, table, gpa) implies below.insert(
            addr,
        ).contains(gpa) by {
            if addr != gpa {
                assert(walk_from_reads(mem, reserved, la, (level - 1) as nat, next, gpa));
                assert(below.contains(gpa));
            }
        }
    }
}

} // verus!
