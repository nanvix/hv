// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! 32-bit paging (SDM Vol. 3A §5.3).
//!
//! Translations and access rights are those of `paging`, which 32-bit paging shares (§5.6):
//! entries have no execute-disable flag. The model assumes that the processor supports the PAT,
//! as every processor with VMX does, so that bit 7 of a PTE and bit 12 of a PDE that maps a
//! 4-MByte page select a PAT entry rather than being reserved (§5.9.2).

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::addr::*;
#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::paging::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The controls and features that 32-bit paging depends on.
pub struct Paging32Mode {
    /// CR4.PSE: a PDE with PS = 1 maps a 4-MByte page.
    pub pse: bool,
    /// Whether the processor supports PSE-36 (CPUID.01H:EDX\[17\]), which lets 4-MByte pages lie
    /// above 4 GBytes (§5.1.4).
    pub pse36: bool,
    /// MAXPHYADDR (§5.1.4).
    pub maxphyaddr: u64,
}

/// The 4-byte entry at the 4-byte-aligned physical address `addr`. Memory is little-endian, so
/// it's the low half of the 8-byte value at `addr`, or the high half of the one at `addr - 4`.
pub open spec fn entry32(mem: PhysMem, addr: PhysAddr) -> u64 {
    if bit(addr, 2) {
        mem(addr & !7u64) >> 32
    } else {
        mem(addr & !7u64) & 0xffff_ffff
    }
}

/// M, the physical-address width of 4-MByte pages: MAXPHYADDR, at most 40, with PSE-36, and 32
/// without (Table 5-4).
pub open spec fn pse_width(mode: Paging32Mode) -> u64 {
    if !mode.pse36 || mode.maxphyaddr <= 32 {
        32
    } else if mode.maxphyaddr >= 40 {
        40
    } else {
        mode.maxphyaddr
    }
}

/// The address of the PDE for `la`: bits 31:12 of CR3 and bits 31:22 of `la` (§5.3).
pub open spec fn pde_addr(cr3: u64, la: LinearAddr) -> PhysAddr {
    (cr3 & mask(31, 12)) | (bits(la, 31, 22) << 2)
}

/// The address of the PTE for `la` in the page table that `pde` references: bits 31:12 of the
/// PDE and bits 21:12 of `la` (§5.3).
pub open spec fn pte_addr(pde: u64, la: LinearAddr) -> PhysAddr {
    (pde & mask(31, 12)) | (bits(la, 21, 12) << 2)
}

/// Whether a PDE that maps a 4-MByte page sets a reserved bit: one of bits 21:(M-19)
/// (Table 5-4).
pub open spec fn pde_4m_reserved(mode: Paging32Mode, pde: u64) -> bool {
    pde & mask(21, (pse_width(mode) - 19) as u64) != 0
}

/// The translation that a PDE mapping a 4-MByte page produces: bits 31:22 of the page's address
/// are bits 31:22 of the PDE, and bits (M-1):32 are bits (M-20):13 (Table 5-4).
pub open spec fn translation_4m(pde: u64) -> Translation {
    Translation {
        page: (pde & mask(31, 22)) | ((pde & mask(20, 13)) << 19),
        size: PageSize::Size4M,
        rights: entry_rights(pde),
        pat_index: bits(pde, 4, 3) | (bits(pde, 12, 12) << 2),
        global: bit(pde, 8),
        pkey: 0,
    }
}

/// The translation of `la` through the paging structures that CR3 locates (§5.3). Linear
/// addresses are 32 bits wide: bits 63:32 of `la` are ignored. The PDE's and PTE's R/W and U/S
/// flags determine the rights; their bit 63 is always 0, so execution is never disabled.
pub open spec fn walk32(mem: PhysMem, mode: Paging32Mode, cr3: u64, la: LinearAddr) -> WalkResult {
    let pde = entry32(mem, pde_addr(cr3, la));
    if !bit(pde, 0) {
        WalkResult::NotPresent
    } else if mode.pse && bit(pde, 7) {
        if pde_4m_reserved(mode, pde) {
            WalkResult::ReservedBit
        } else {
            WalkResult::Translated(translation_4m(pde))
        }
    } else {
        let pte = entry32(mem, pte_addr(pde, la));
        if !bit(pte, 0) {
            WalkResult::NotPresent
        } else {
            WalkResult::Translated(
                leaf_translation(pte, 1, entry_rights(pde).and(entry_rights(pte))),
            )
        }
    }
}

} // verus!
