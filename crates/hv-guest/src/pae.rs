// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The walk of PAE paging.

use vstd::prelude::*;

use crate::bits::{bit, bits, mask};
use crate::ia32e::is_leaf;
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
use hv_hwspec::pae::{self, PaeMode};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Whether a present PDPTE sets a reserved bit: one of bits 2:1, 8:5, and 63:MAXPHYADDR. MOV to
/// CR3 refuses to load the four PDPTEs if one of them does.
pub fn pdpte_reserved_bit_set(c: &Controls, pdpte: u64) -> (reserved: bool)
    requires
        c.maxphyaddr <= 52,
    ensures
        reserved == pae::pdpte_reserved_bit_set(
            PaeMode { nxe: c.nxe, maxphyaddr: c.maxphyaddr },
            pdpte,
        ),
{
    pdpte & (mask(2, 1) | mask(8, 5) | mask(63, c.maxphyaddr)) != 0
}

/// Whether a present PDE (at level 2) or PTE (at level 1) sets a reserved bit.
fn reserved_bit_set(c: &Controls, entry: u64, level: u64) -> (reserved: bool)
    requires
        c.maxphyaddr <= 52,
    ensures
        reserved == pae::pae_reserved_bit_set(
            PaeMode { nxe: c.nxe, maxphyaddr: c.maxphyaddr },
            entry,
            level as nat,
        ),
{
    let large_page = level == 2 && bit(entry, 7) && entry & mask(20, 13) != 0;
    entry & mask(62, c.maxphyaddr) != 0 || (!c.nxe && bit(entry, 63)) || large_page
}

/// Translates `la` through the PDPTE registers `pdptes`, with the NXE and MAXPHYADDR of `c`.
/// Unless it reports a word that it couldn't read, it read every word that the walk reads.
pub fn walk<M: GpaReader>(mem: &M, c: &Controls, pdptes: &[u64; 4], la: u64) -> (r: Walk)
    requires
        c.maxphyaddr <= 52,
    ensures
        walk_matches(
            mem,
            r,
            pae::pae_walk(mem.mem(), PaeMode { nxe: c.nxe, maxphyaddr: c.maxphyaddr }, pdptes@, la),
        ),
        r matches Err(Fault::Unreadable(gpa)) ==> spec::walk_reads(
            mem.mem(),
            PaeMode { nxe: c.nxe, maxphyaddr: c.maxphyaddr },
            pdptes@,
            la,
            gpa,
        ),
        !(r matches Err(Fault::Unreadable(_))) ==> forall|gpa: u64| #[trigger]
            spec::walk_reads(
                mem.mem(),
                PaeMode { nxe: c.nxe, maxphyaddr: c.maxphyaddr },
                pdptes@,
                la,
                gpa,
            ) ==> mem.readable(gpa),
{
    let ghost mode = PaeMode { nxe: c.nxe, maxphyaddr: c.maxphyaddr };
    let index = bits(la, 31, 30);
    proof {
        proofs::lemma_pdpte_index(la);
    }
    let pdpte = pdptes[index as usize];
    if !bit(pdpte, 0) {
        return Err(Fault::NotPresent);
    }
    if pdpte_reserved_bit_set(c, pdpte) {
        return Err(Fault::ReservedBit);
    }
    let mut level: u64 = 2;
    let mut table = pdpte & mask(51, 12);
    let mut rights = Rights::unrestricted();
    loop
        invariant
            1 <= level <= 2,
            c.maxphyaddr <= 52,
            mode == (PaeMode { nxe: c.nxe, maxphyaddr: c.maxphyaddr }),
            pae::pae_walk_from(mem.mem(), mode, la, level as nat, table, rights@) == pae::pae_walk(
                mem.mem(),
                mode,
                pdptes@,
                la,
            ),
            forall|gpa: u64| #[trigger]
                walk_from_reads(mem.mem(), spec::reserved(mode), la, level as nat, table, gpa)
                    ==> spec::walk_reads(mem.mem(), mode, pdptes@, la, gpa),
            forall|gpa: u64| #[trigger]
                spec::walk_reads(mem.mem(), mode, pdptes@, la, gpa) ==> mem.readable(gpa)
                    || walk_from_reads(
                    mem.mem(),
                    spec::reserved(mode),
                    la,
                    level as nat,
                    table,
                    gpa,
                ),
        decreases level,
    {
        let addr = entry_addr(table, la, level);
        proof {
            lemma_reads_entry(mem.mem(), spec::reserved(mode), la, level as nat, table);
            lemma_reads_step(mem.mem(), spec::reserved(mode), la, level as nat, table);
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
            lemma_reads_descend(mem.mem(), spec::reserved(mode), la, level as nat, table);
        }
        table = entry & mask(51, 12);
        rights = rights_here;
        level -= 1;
    }
}

} // verus!
