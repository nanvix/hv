// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The walk of 32-bit paging.

use vstd::prelude::*;

use crate::bits::{bit, bits, mask};
use crate::memory::{GpaReader, read_u32};
use crate::translation::{Fault, PageSize, Rights, Translation, Walk};

#[cfg(verus_only)]
use crate::translation::spec::walk_matches;
#[cfg(verus_only)]
use hv_hwspec::paging32::{self, Paging32Mode};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Translates `la` through the paging structures that `cr3` locates, with CR4.PSE = `pse`, on a
/// processor with MAXPHYADDR `maxphyaddr` that supports PSE-36 if `pse36`. Unless it reports a word
/// that it couldn't read, it read every word that the walk reads.
pub fn walk<M: GpaReader>(
    mem: &M,
    pse: bool,
    pse36: bool,
    maxphyaddr: u64,
    cr3: u64,
    la: u64,
) -> (r: Walk)
    ensures
        walk_matches(
            mem,
            r,
            paging32::walk32(mem.mem(), Paging32Mode { pse, pse36, maxphyaddr }, cr3, la),
        ),
        r matches Err(Fault::Unreadable(gpa)) ==> spec::walk_reads(
            mem.mem(),
            Paging32Mode { pse, pse36, maxphyaddr },
            cr3,
            la,
            gpa,
        ),
        !(r matches Err(Fault::Unreadable(_))) ==> forall|gpa: u64| #[trigger]
            spec::walk_reads(mem.mem(), Paging32Mode { pse, pse36, maxphyaddr }, cr3, la, gpa)
                ==> mem.readable(gpa),
{
    let pde_addr = (cr3 & mask(31, 12)) | (bits(la, 31, 22) << 2);
    proof {
        proofs::lemma_entry_aligned(cr3, hv_hwspec::bits::bits(la, 31, 22));
    }
    let pde = match read_u32(mem, pde_addr) {
        Some(pde) => pde,
        None => return Err(Fault::Unreadable(pde_addr & !7u64)),
    };
    if !bit(pde, 0) {
        return Err(Fault::NotPresent);
    }
    if pse && bit(pde, 7) {
        // M, the physical-address width of 4-MByte pages.
        let m = if !pse36 || maxphyaddr <= 32 {
            32
        } else if maxphyaddr >= 40 {
            40
        } else {
            maxphyaddr
        };
        if pde & mask(21, m - 19) != 0 {
            return Err(Fault::ReservedBit);
        }
        return Ok(
            Translation {
                page: (pde & mask(31, 22)) | ((pde & mask(20, 13)) << 19),
                size: PageSize::Size4M,
                rights: Rights::of_entry(pde),
                pat_index: bits(pde, 4, 3) | (bits(pde, 12, 12) << 2),
                global: bit(pde, 8),
                pkey: 0,
            },
        );
    }
    let pte_addr = (pde & mask(31, 12)) | (bits(la, 21, 12) << 2);
    proof {
        proofs::lemma_entry_aligned(pde, hv_hwspec::bits::bits(la, 21, 12));
    }
    let pte = match read_u32(mem, pte_addr) {
        Some(pte) => pte,
        None => return Err(Fault::Unreadable(pte_addr & !7u64)),
    };
    if !bit(pte, 0) {
        return Err(Fault::NotPresent);
    }
    Ok(Translation::of_leaf(pte, 1, Rights::of_entry(pde).and(Rights::of_entry(pte))))
}

} // verus!
