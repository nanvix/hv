// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! PAE paging (SDM Vol. 3A §5.4).
//!
//! Translations, the formats that PAE paging shares with 4-level paging, and access rights are
//! those of `paging` (§5.6). PAE paging translates through the four PDPTE registers, which the
//! processor loads from memory only when software changes CR3 or the paging mode (§5.4.1); with
//! EPT, VM entries load them from the guest-state area and VM exits save them there (Vol. 3C
//! §29.3.2.4, §30.3.4). Later writes to the PDPT in memory don't change them.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::addr::*;
#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::paging::*;
#[cfg(verus_only)]
use crate::table::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The controls and features that PAE paging depends on.
pub struct PaeMode {
    /// IA32_EFER.NXE: bit 63 of a PDE or PTE is the execute-disable flag (XD) rather than
    /// reserved.
    pub nxe: bool,
    /// MAXPHYADDR (§5.1.4): bits 62:MAXPHYADDR of a present PDE or PTE are reserved.
    pub maxphyaddr: u64,
}

/// Whether a present PDPTE sets a reserved bit: one of bits 2:1, 8:5, and 63:MAXPHYADDR
/// (Table 5-8). Loading such a PDPTE into the PDPTE registers fails, by a general-protection
/// exception or a failed VM entry (§5.4.1, Vol. 3C §29.3.1.6), so the registers never hold one;
/// the model treats one as a reserved-bit fault.
pub open spec fn pdpte_reserved_bit_set(mode: PaeMode, pdpte: u64) -> bool {
    pdpte & (mask(2, 1) | mask(8, 5) | mask(63, mode.maxphyaddr)) != 0
}

/// Whether a present PDE (at level 2) or PTE (at level 1) sets a reserved bit: one of bits
/// 62:MAXPHYADDR, bit 63 if IA32_EFER.NXE = 0, or bits 20:13 of a PDE that maps a 2-MByte page
/// (Tables 5-9 to 5-11).
pub open spec fn pae_reserved_bit_set(mode: PaeMode, entry: u64, level: nat) -> bool {
    ||| entry & mask(62, mode.maxphyaddr) != 0
    ||| !mode.nxe && bit(entry, 63)
    ||| level == 2 && bit(entry, 7) && entry & mask(20, 13) != 0
}

/// The translation of `la` that continues in the table at `table`, a page directory at level 2
/// or a page table at level 1, with the rights of the entries above it (§5.4.2). PDEs and PTEs
/// have the formats of 4-level paging's, except for the reserved bits; a PDE with PS = 1 maps a
/// 2-MByte page.
pub open spec fn pae_walk_from(
    mem: PhysMem,
    mode: PaeMode,
    la: LinearAddr,
    level: nat,
    table: PhysAddr,
    rights: Rights,
) -> WalkResult
    decreases level,
{
    let entry = mem(entry_addr(table, la, level));
    let rights = rights.and(entry_rights(entry));
    if level == 0 || !bit(entry, 0) {
        WalkResult::NotPresent
    } else if pae_reserved_bit_set(mode, entry, level) {
        WalkResult::ReservedBit
    } else if is_leaf(entry, level) {
        WalkResult::Translated(leaf_translation(entry, level, rights))
    } else {
        pae_walk_from(mem, mode, la, (level - 1) as nat, entry & mask(51, 12), rights)
    }
}

/// The translation of `la` through the PDPTE registers `pdptes` (§5.4.2): bits 31:30 of `la`
/// select a PDPTE, which locates the page directory. Linear addresses are 32 bits wide: bits
/// 63:32 of `la` are ignored. PDPTEs have no R/W, U/S, or XD flags, so the PDE and the PTE
/// determine the rights.
pub open spec fn pae_walk(
    mem: PhysMem,
    mode: PaeMode,
    pdptes: Seq<u64>,
    la: LinearAddr,
) -> WalkResult
    recommends
        pdptes.len() == 4,
{
    let pdpte = pdptes[bits(la, 31, 30) as int];
    if !bit(pdpte, 0) {
        WalkResult::NotPresent
    } else if pdpte_reserved_bit_set(mode, pdpte) {
        WalkResult::ReservedBit
    } else {
        pae_walk_from(mem, mode, la, 2, pdpte & mask(51, 12), Rights::unrestricted())
    }
}

} // verus!
