// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Linear-address translation in every paging mode (SDM Vol. 3A §5.1).
//!
//! CR0.PG, CR4.PAE, IA32_EFER.LME, and CR4.LA57 select the paging mode (Table 5-1). With CR0.PG
//! = 0, which includes real mode, linear addresses are physical addresses and paging restricts no
//! access. As in `paging`, linear-address pre-processing (§4) is outside the model.

use crate::addr::*;
use crate::paging::*;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::pae::*;
#[cfg(verus_only)]
use crate::paging32::*;
#[cfg(verus_only)]
use crate::pkeys::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The processor features that translation depends on (§5.1.4).
pub struct Features {
    /// MAXPHYADDR.
    pub maxphyaddr: u64,
    /// Whether a PDPTE of 4-level and 5-level paging may map a 1-GByte page
    /// (CPUID.80000001H:EDX\[26\]).
    pub page_1g: bool,
    /// Whether 32-bit paging supports PSE-36 (CPUID.01H:EDX\[17\]).
    pub pse36: bool,
    /// The processor is AMD's or Hygon's, whose 4-level and 5-level paging reserves bit 8 of a
    /// PML5E and of a PML4E (`PagingMode::amd`).
    pub amd: bool,
}

/// The registers that translation depends on.
pub struct LinearRegs {
    pub cr0: u64,
    pub cr3: u64,
    pub cr4: u64,
    /// IA32_EFER.
    pub efer: u64,
    /// The four PDPTE registers, which PAE paging translates through (§5.4.1).
    pub pdptes: Seq<u64>,
    /// PKRU.
    pub pkru: u64,
    /// IA32_PKRS.
    pub pkrs: u64,
}

/// A paging mode (Table 5-1).
pub enum PagingKind {
    /// CR0.PG = 0.
    Off,
    /// CR0.PG = 1 and CR4.PAE = 0. IA32_EFER.LME is then 0.
    Bits32,
    /// CR0.PG = 1, CR4.PAE = 1, and IA32_EFER.LME = 0.
    Pae,
    /// CR0.PG = 1, CR4.PAE = 1, IA32_EFER.LME = 1, and CR4.LA57 = 0.
    Level4,
    /// CR0.PG = 1, CR4.PAE = 1, IA32_EFER.LME = 1, and CR4.LA57 = 1.
    Level5,
}

/// The paging mode: CR0.PG is bit 31, CR4.PAE bit 5, IA32_EFER.LME bit 8, and CR4.LA57 bit 12.
pub open spec fn paging_kind(regs: LinearRegs) -> PagingKind {
    if !bit(regs.cr0, 31) {
        PagingKind::Off
    } else if !bit(regs.cr4, 5) {
        PagingKind::Bits32
    } else if !bit(regs.efer, 8) {
        PagingKind::Pae
    } else if !bit(regs.cr4, 12) {
        PagingKind::Level4
    } else {
        PagingKind::Level5
    }
}

/// The controls of 4-level and 5-level paging (§5.1.3): CR4.LA57, IA32_EFER.NXE (bit 11), CR0.WP
/// (bit 16), CR4.SMEP (bit 20), and CR4.SMAP (bit 21). The last four determine the access rights
/// in every paging mode (§5.6.1).
pub open spec fn paging_mode(features: Features, regs: LinearRegs) -> PagingMode {
    PagingMode {
        la57: bit(regs.cr4, 12),
        nxe: bit(regs.efer, 11),
        wp: bit(regs.cr0, 16),
        smep: bit(regs.cr4, 20),
        smap: bit(regs.cr4, 21),
        maxphyaddr: features.maxphyaddr,
        page_1g: features.page_1g,
        amd: features.amd,
    }
}

/// The outcome of translating a linear address.
pub enum LinearResult {
    /// Paging is off: the linear address, which is 32 bits wide, is the physical address, and
    /// every access is permitted.
    Unpaged(PhysAddr),
    /// The outcome of the paging mode's walk.
    Paged(WalkResult),
}

/// The translation of `la` in the paging mode that `regs` select. 32-bit paging takes CR4.PSE
/// (bit 4), and PAE paging IA32_EFER.NXE.
pub open spec fn translate(
    mem: PhysMem,
    features: Features,
    regs: LinearRegs,
    la: LinearAddr,
) -> LinearResult {
    match paging_kind(regs) {
        PagingKind::Off => LinearResult::Unpaged(la & mask(31, 0)),
        PagingKind::Bits32 => {
            let mode = Paging32Mode {
                pse: bit(regs.cr4, 4),
                pse36: features.pse36,
                maxphyaddr: features.maxphyaddr,
            };
            LinearResult::Paged(walk32(mem, mode, regs.cr3, la))
        },
        PagingKind::Pae => {
            let mode = PaeMode { nxe: bit(regs.efer, 11), maxphyaddr: features.maxphyaddr };
            LinearResult::Paged(pae_walk(mem, mode, regs.pdptes, la))
        },
        _ => LinearResult::Paged(walk(mem, paging_mode(features, regs), regs.cr3, la)),
    }
}

/// Whether translation `t`, from a walk in the paging mode that `regs` select, permits access
/// `a`: by the access rights, and with 4-level and 5-level paging by the protection key, with
/// CR4.PKE (bit 22) and CR4.PKS (bit 24).
pub open spec fn access_permitted(
    features: Features,
    regs: LinearRegs,
    t: Translation,
    a: Access,
) -> bool {
    let keyed = paging_kind(regs) is Level4 || paging_kind(regs) is Level5;
    let keys = KeyRegs {
        pke: keyed && bit(regs.cr4, 22),
        pks: keyed && bit(regs.cr4, 24),
        wp: bit(regs.cr0, 16),
        pkru: regs.pkru,
        pkrs: regs.pkrs,
    };
    access_allowed(paging_mode(features, regs), t, a) && key_allows(keys, t, a)
}

} // verus!
