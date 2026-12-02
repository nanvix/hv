// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The extended page-table mechanism, EPT (SDM Vol. 3C §31.3).
//!
//! The model is 4-level and 5-level EPT with the "mode-based execute control for EPT", "EPT
//! paging-write control", "sub-page write permissions for EPT", "guest-paging verification", and
//! "EPT-violation #VE" controls all 0, and with accessed and dirty flags and supervisor
//! shadow-stack control disabled (EPTP bits 6 and 7 are 0). Under these settings the processor
//! never writes EPT paging structures.

use crate::addr::*;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::table::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The EPT features that translation depends on: IA32_VMX_EPT_VPID_CAP (Appendix A.10) and
/// MAXPHYADDR.
pub struct EptCaps {
    /// Bit 0: execute-only translations are supported.
    pub execute_only: bool,
    /// Bit 16: an EPT PDE may map a 2-MByte page.
    pub page_2m: bool,
    /// Bit 17: an EPT PDPTE may map a 1-GByte page.
    pub page_1g: bool,
    /// MAXPHYADDR: bits 51:MAXPHYADDR of a present entry are reserved (§31.3.2).
    pub maxphyaddr: u64,
}

/// The EPT root table address, EPTRTA: bits 51:12 of the EPTP (Table 27-9). Guest-physical
/// mappings are cached under this tag (§31.4.2).
pub open spec fn eptrta(eptp: u64) -> PhysAddr {
    eptp & mask(51, 12)
}

/// The EPT page-walk length: one more than EPTP bits 5:3 (Table 27-9). VM entry accepts only the
/// lengths that IA32_VMX_EPT_VPID_CAP reports, 4 or 5 (§29.2.1.1), so the walk has 4 or 5 levels.
pub open spec fn ept_levels(eptp: u64) -> nat {
    (bits(eptp, 5, 3) + 1) as nat
}

/// Whether an entry is present: one of bits 2:0 is set (§31.3.2).
pub open spec fn ept_present(entry: u64) -> bool {
    entry & 7 != 0
}

/// Whether a present entry at `level` maps a page: an EPT PTE, or an EPT PDE or PDPTE with bit 7
/// set.
pub open spec fn ept_is_leaf(entry: u64, level: nat) -> bool {
    level == 1 || ((level == 2 || level == 3) && bit(entry, 7))
}

/// Whether a present entry at `level` is misconfigured (§31.3.3.1, Tables 31-1 to 31-7).
pub open spec fn ept_misconfigured(caps: EptCaps, entry: u64, level: nat) -> bool {
    let memory_type = bits(entry, 5, 3);
    ||| !bit(entry, 0) && bit(entry, 1)
    ||| !bit(entry, 0) && bit(entry, 2) && !caps.execute_only
    ||| caps.maxphyaddr < 52 && entry & mask(51, caps.maxphyaddr) != 0
    ||| !ept_is_leaf(entry, level) && entry & mask(7, 3) != 0
    ||| level == 3 && bit(entry, 7) && (!caps.page_1g || entry & mask(29, 12) != 0)
    ||| level == 2 && bit(entry, 7) && (!caps.page_2m || entry & mask(20, 12) != 0)
    ||| ept_is_leaf(entry, level) && (memory_type == 2 || memory_type == 3 || memory_type == 7)
}

/// The permissions of one entry: bit 0 read, bit 1 write, and bit 2 execute.
pub open spec fn ept_entry_perms(entry: u64) -> Perms {
    Perms { read: bit(entry, 0), write: bit(entry, 1), execute: bit(entry, 2) }
}

/// A translation of a guest-physical page: what a guest-physical TLB entry caches (§31.4.1).
pub struct EptTranslation {
    /// The physical address of the page.
    pub page: PhysAddr,
    pub size: PageSize,
    /// The permissions of every entry used, ANDed. An access that they don't permit is an EPT
    /// violation; the processor's reads of guest paging structures are reads, and its writes of
    /// their accessed and dirty flags are writes (§31.3.3.2).
    pub perms: Perms,
    /// The EPT memory type: bits 5:3 of the leaf (§31.3.7.2).
    pub memory_type: u64,
    /// Bit 6 of the leaf: ignore the PAT memory type.
    pub ignore_pat: bool,
}

/// The outcome of translating a guest-physical address (§31.3.3).
pub enum EptResult {
    Translated(EptTranslation),
    /// An entry is not present, or the address is too wide: an EPT violation.
    Violation,
    /// A present entry is misconfigured: an EPT misconfiguration.
    Misconfig,
}

/// The translation that a leaf entry at `level` produces.
pub open spec fn ept_leaf_translation(entry: u64, level: nat, perms: Perms) -> EptTranslation {
    let size = PageSize::from_level(level);
    EptTranslation {
        page: entry & mask(51, size.shift()),
        size,
        perms,
        memory_type: bits(entry, 5, 3),
        ignore_pat: bit(entry, 6),
    }
}

/// The translation of `gpa` that continues in the table at `table`, at `level`, with the
/// permissions of the entries above it (§31.3.2, §31.3.3.3).
pub open spec fn ept_walk_from(
    mem: PhysMem,
    caps: EptCaps,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
) -> EptResult
    decreases level,
{
    let entry = mem(entry_addr(table, gpa, level));
    let perms = perms.and(ept_entry_perms(entry));
    if level == 0 || !ept_present(entry) {
        EptResult::Violation
    } else if ept_misconfigured(caps, entry, level) {
        EptResult::Misconfig
    } else if ept_is_leaf(entry, level) {
        EptResult::Translated(ept_leaf_translation(entry, level, perms))
    } else {
        ept_walk_from(mem, caps, gpa, (level - 1) as nat, entry & mask(51, 12), perms)
    }
}

/// The translation of `gpa` through the EPT paging structures that `eptp` locates. The walk
/// starts at EPTRTA, since `entry_addr` takes bits 51:12 of the EPTP. `gpa` is below 2^52, as
/// guest-physical addresses architecturally are; with 4-level EPT, one that sets any of bits
/// 51:48 causes an EPT violation (§31.3.2).
pub open spec fn ept_walk(mem: PhysMem, caps: EptCaps, eptp: u64, gpa: GuestPhysAddr) -> EptResult {
    if ept_levels(eptp) == 4 && gpa & mask(51, 48) != 0 {
        EptResult::Violation
    } else {
        ept_walk_from(mem, caps, gpa, ept_levels(eptp), eptp, Perms::all())
    }
}

/// The physical address that `gpa` translates to.
pub open spec fn ept_phys_addr(t: EptTranslation, gpa: GuestPhysAddr) -> PhysAddr {
    t.page | t.size.offset(gpa)
}

} // verus!
