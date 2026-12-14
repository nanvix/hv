// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The walk of 4-level and 5-level paging.

use vstd::prelude::*;

use crate::bits::{bit, mask};
use crate::memory::GpaReader;
use crate::regs::Controls;
use crate::table::entry_addr;
use crate::translation::{Fault, Rights, Translation, Walk};

#[cfg(verus_only)]
use crate::table::proofs::{lemma_reads_descend, lemma_reads_entry, lemma_reads_step};
#[cfg(verus_only)]
use crate::table::spec::walk_from_reads;
#[cfg(verus_only)]
use crate::translation::spec::walk_matches;
#[cfg(verus_only)]
use hv_hwspec::paging;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Whether `la` is canonical: bits 63:47, or 63:56 with 5-level paging, are all equal.
fn is_canonical(c: &Controls, la: u64) -> (canonical: bool)
    ensures
        canonical == paging::is_canonical(c@, la),
{
    let top: u64 = if c.la57 {
        56
    } else {
        47
    };
    la >> top == 0 || la >> top == u64::MAX >> top
}

/// Whether a present entry at `level` maps a page: a PTE, or a PDE or PDPTE with PS = 1.
pub(crate) fn is_leaf(entry: u64, level: u64) -> (leaf: bool)
    ensures
        leaf == paging::is_leaf(entry, level as nat),
{
    level == 1 || ((level == 2 || level == 3) && bit(entry, 7))
}

/// Whether a present entry at `level` sets a reserved bit, which in a PML5E or PML4E includes bit
/// 8 on AMD's processors.
fn reserved_bit_set(c: &Controls, entry: u64, level: u64) -> (reserved: bool)
    requires
        1 <= level <= 5,
        c.maxphyaddr <= 52,
    ensures
        reserved == paging::reserved_bit_set(c@, entry, level as nat),
{
    let above_maxphyaddr = c.maxphyaddr < 52 && entry & mask(51, c.maxphyaddr) != 0;
    let execute_disable = !c.nxe && bit(entry, 63);
    let large_page = if level == 3 {
        !c.page_1g || entry & mask(29, 13) != 0
    } else {
        level == 2 && entry & mask(20, 13) != 0
    };
    let top_level = level >= 4 && (bit(entry, 7) || (c.amd && bit(entry, 8)));
    above_maxphyaddr || execute_disable || top_level || (bit(entry, 7) && large_page)
}

/// Translates `la` through the paging structures that `cr3` locates, with 4-level or 5-level
/// paging as `c` selects. Unless it reports a word that it couldn't read, it read every word that
/// the walk reads.
pub fn walk<M: GpaReader>(mem: &M, c: &Controls, cr3: u64, la: u64) -> (r: Walk)
    requires
        c.maxphyaddr <= 52,
    ensures
        walk_matches(mem, r, paging::walk(mem.mem(), c@, cr3, la)),
        r matches Err(Fault::Unreadable(gpa)) ==> spec::walk_reads(mem.mem(), c@, cr3, la, gpa),
        !(r matches Err(Fault::Unreadable(_))) ==> forall|gpa: u64| #[trigger]
            spec::walk_reads(mem.mem(), c@, cr3, la, gpa) ==> mem.readable(gpa),
{
    if !is_canonical(c, la) {
        return Err(Fault::NonCanonical);
    }
    let mut level: u64 = if c.la57 {
        5
    } else {
        4
    };
    let mut table = cr3;
    let mut rights = Rights::unrestricted();
    loop
        invariant
            1 <= level <= 5,
            c.maxphyaddr <= 52,
            paging::walk_from(mem.mem(), c@, la, level as nat, table, rights@) == paging::walk(
                mem.mem(),
                c@,
                cr3,
                la,
            ),
            forall|gpa: u64| #[trigger]
                walk_from_reads(mem.mem(), spec::reserved(c@), la, level as nat, table, gpa)
                    ==> spec::walk_reads(mem.mem(), c@, cr3, la, gpa),
            forall|gpa: u64| #[trigger]
                spec::walk_reads(mem.mem(), c@, cr3, la, gpa) ==> mem.readable(gpa)
                    || walk_from_reads(mem.mem(), spec::reserved(c@), la, level as nat, table, gpa),
        decreases level,
    {
        let addr = entry_addr(table, la, level);
        proof {
            lemma_reads_entry(mem.mem(), spec::reserved(c@), la, level as nat, table);
            lemma_reads_step(mem.mem(), spec::reserved(c@), la, level as nat, table);
        }
        let entry = match mem.read_u64(addr) {
            Some(entry) => entry,
            None => return Err(Fault::Unreadable(addr)),
        };
        let rights_here = rights.and(Rights::of_entry(entry));
        if !bit(entry, 0) {
            return Err(Fault::NotPresent);
        }
        if reserved_bit_set(c, entry, level) {
            return Err(Fault::ReservedBit);
        }
        if is_leaf(entry, level) {
            return Ok(Translation::of_leaf(entry, level, rights_here));
        }
        proof {
            lemma_reads_descend(mem.mem(), spec::reserved(c@), la, level as nat, table);
        }
        table = entry & mask(51, 12);
        rights = rights_here;
        level -= 1;
    }
}

} // verus!
