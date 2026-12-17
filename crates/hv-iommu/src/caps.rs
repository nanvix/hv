// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The capabilities of a remapping hardware unit (§11.4.2, §11.4.3), and what hv requires of
//! every unit before it starts (docs/PLAN.md §4.2).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The address-width encoding of the 4-level second-stage tables that hv uses: AW = 2, a 48-bit
/// adjusted guest address width (§9.3).
pub const AW_4_LEVEL: u64 = 2;

/// What hv uses of a unit's Capability Register (CAP_REG) and Extended Capability Register
/// (ECAP_REG), with the platform's host address width. Its view is the hardware model's
/// `VtdCaps`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Caps {
    /// The host address width, HAW: the DMAR's Host Address Width field plus one.
    pub haw: u64,
    /// CAP_REG.ND (bits 2:0): domain IDs are 4 + 2 * ND bits wide.
    pub nd: u64,
    /// CAP_REG.RWBF (bit 4): the unit sees table updates only after a write-buffer flush.
    pub rwbf: bool,
    /// CAP_REG.CM (bit 7): caching mode, in which the unit may cache entries that fault.
    pub cm: bool,
    /// CAP_REG.PLMR (bit 5) and PHMR (bit 6): the unit has a protected low or high memory
    /// region, which firmware may have enabled.
    pub plmr: bool,
    pub phmr: bool,
    /// CAP_REG.SAGAW (bits 12:8): bit AW is set if the unit supports address width AW.
    pub sagaw: u64,
    /// CAP_REG.MGAW (bits 21:16) plus one: the maximum guest address width.
    pub mgaw: u64,
    /// CAP_REG.FRO (bits 33:24) times 16: the offset of the first fault-recording register.
    pub fro: u64,
    /// CAP_REG.SSLPS (bits 37:34) bits 0 and 1: 2-MByte and 1-GByte pages.
    pub page_2m: bool,
    pub page_1g: bool,
    /// CAP_REG.PSI (bit 39): page-selective-within-domain IOTLB invalidation.
    pub psi: bool,
    /// CAP_REG.NFR (bits 47:40) plus one: the number of fault-recording registers.
    pub nfr: u64,
    /// CAP_REG.MAMV (bits 53:48): the largest address mask of a page-selective invalidation.
    pub mamv: u64,
    /// CAP_REG.DRD (bit 55) and DWD (bit 54): the unit drains reads and writes when an IOTLB
    /// invalidation asks for it.
    pub drd: bool,
    pub dwd: bool,
    /// VER_REG.MAX (bits 7:4): the architecture's major version. Units of version 2 or later
    /// drain whether or not an invalidation asks.
    pub major_version: u64,
    /// ECAP_REG.C (bit 0): the unit snoops its accesses to translation structures. If it
    /// doesn't, hv's table writes must reach memory past the CPU caches.
    pub coherent: bool,
    /// ECAP_REG.QI (bit 1): queued invalidation.
    pub qi: bool,
    /// ECAP_REG.DT (bit 2): device-TLBs.
    pub device_tlb: bool,
    /// ECAP_REG.PT (bit 6): pass-through translation.
    pub pass_through: bool,
    /// ECAP_REG.SC (bit 7): snoop control.
    pub snoop_control: bool,
}

/// Why hv can't use a remapping unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unsupported {
    /// The unit sees table updates only after a write-buffer flush (CAP_REG.RWBF).
    WriteBufferFlush,
    /// The unit may cache entries that fault (CAP_REG.CM), as virtual IOMMUs do.
    CachingMode,
    /// The unit can't drain reads and writes on IOTLB invalidation (VER_REG, CAP_REG.DRD and
    /// DWD), so hv couldn't tell when DMA through a removed translation is over.
    NoDraining,
    /// The unit lacks queued invalidation (ECAP_REG.QI).
    NoQueuedInvalidation,
    /// The unit lacks 4-level second-stage tables (CAP_REG.SAGAW).
    NoFourLevelTables,
    /// The unit's maximum guest address width (CAP_REG.MGAW) is under 30 bits, narrower than a
    /// 1-GByte page, which the hardware model of the IOTLB assumes it covers.
    NarrowGuestAddresses,
}

impl Caps {
    /// Decodes the version register `ver` (VER_REG) and the capability registers `cap`
    /// (CAP_REG) and `ecap` (ECAP_REG) of a unit, on a platform whose DMAR reports
    /// `host_address_width`: the host address width minus one.
    pub fn new(host_address_width: u8, ver: u32, cap: u64, ecap: u64) -> (caps: Caps)
        ensures
            caps == spec::spec_caps(host_address_width, ver, cap, ecap),
            caps@ == hv_hwspec::vtd::vtd_caps(host_address_width, ver, cap, ecap),
    {
        proof {
            proofs::lemma_fields(ver, cap);
        }
        Caps {
            haw: host_address_width as u64 + 1,
            nd: cap & 0x7,
            rwbf: cap & (1u64 << 4u64) != 0,
            cm: cap & (1u64 << 7u64) != 0,
            plmr: cap & (1u64 << 5u64) != 0,
            phmr: cap & (1u64 << 6u64) != 0,
            sagaw: (cap >> 8u64) & 0x1f,
            mgaw: ((cap >> 16u64) & 0x3f) + 1,
            fro: ((cap >> 24u64) & 0x3ff) * 16,
            page_2m: cap & (1u64 << 34u64) != 0,
            page_1g: cap & (1u64 << 35u64) != 0,
            psi: cap & (1u64 << 39u64) != 0,
            nfr: ((cap >> 40u64) & 0xff) + 1,
            mamv: (cap >> 48u64) & 0x3f,
            drd: cap & (1u64 << 55u64) != 0,
            dwd: cap & (1u64 << 54u64) != 0,
            major_version: ((ver as u64) >> 4u64) & 0xf,
            coherent: ecap & (1u64 << 0u64) != 0,
            qi: ecap & (1u64 << 1u64) != 0,
            device_tlb: ecap & (1u64 << 2u64) != 0,
            pass_through: ecap & (1u64 << 6u64) != 0,
            snoop_control: ecap & (1u64 << 7u64) != 0,
        }
    }

    /// Checks what hv requires of every unit: no write-buffer flushing and no caching mode, as
    /// the hardware model assumes; draining (docs/PLAN.md §4.5), which units of version 2 or
    /// later always do and older ones do on request; queued invalidation (§6.5.2); 4-level
    /// second-stage tables; and guest addresses of at least 30 bits, as the model of the IOTLB
    /// assumes.
    pub fn check(&self) -> (r: Result<(), Unsupported>)
        ensures
            r is Ok <==> spec::supported(*self),
    {
        if self.rwbf {
            Err(Unsupported::WriteBufferFlush)
        } else if self.cm {
            Err(Unsupported::CachingMode)
        } else if self.major_version < 2 && !(self.drd && self.dwd) {
            Err(Unsupported::NoDraining)
        } else if !self.qi {
            Err(Unsupported::NoQueuedInvalidation)
        } else if self.sagaw & (1u64 << AW_4_LEVEL) == 0 {
            Err(Unsupported::NoFourLevelTables)
        } else if self.mgaw < 30 {
            Err(Unsupported::NarrowGuestAddresses)
        } else {
            Ok(())
        }
    }
}

} // verus!
