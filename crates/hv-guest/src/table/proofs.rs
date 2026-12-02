// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the layout of paging structures and the entries that walks read.

use hv_hwspec::addr::PhysMem;
use hv_hwspec::bits::*;
use hv_hwspec::paging::is_leaf;
use hv_hwspec::table::entry_addr;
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

} // verus!
