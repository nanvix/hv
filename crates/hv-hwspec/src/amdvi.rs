// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! DMA translation by an AMD IOMMU (AMD I/O Virtualization Technology (IOMMU) Specification,
//! publication 48882, revision 3.11 (April 2026), §2.1.2 to §2.1.4, §2.2.2, §2.2.3, §2.2.7.7, §2.5,
//! and the Device Table Base Address, Control, Exclusion Base, and Exclusion Range Limit registers
//! of §3.4.1): which device table entry serves a request, and what the request then accesses. The
//! docs restate the specification's rules in their own words.
//!
//! The model covers an enabled IOMMU without device table segmentation, whose addresses
//! FD_0000_0000h to FF_FFFF_FFFFh keep their special meanings (HTRangeIgnore clear), and whose
//! Performance Optimization is off (PerfOptEn clear, MMIO 016Ch), since with it on, privileged
//! integrated devices, such as GPUs, reach system memory without the IOMMU (§3.4.9). It covers
//! requests with a PASID TLP prefix or without one. The IOMMU looks for that prefix only in a
//! request's first TLP prefix, and the specification leaves undefined what it does with one behind
//! another prefix (§2.2.7.7), so the model leaves such requests out. It leaves open (`None`) what
//! it doesn't model: requests with the prefix to an IOMMU with guest translation enabled, entries
//! that enable guest translation or other optional features, six-level tables, pages larger than 1
//! GByte, and pages whose size an entry encodes in its address (Next Level 7). `cache` models the
//! IOMMU's caches, and `event` the entries of its event log that hv reads. Interrupt remapping,
//! address translation requests, and the IOMMU's commands are left out.
//!
//! *Reading:* requests to FEE0_0000h to FEEF_FFFFh, the MSI window, are the implementation's to
//! take as interrupts or as memory (`AmdViRegs::msi_as_memory`), since no register reports it.
//! Interrupts use the HyperTransport interrupt range of Table 3 (§2.1.4.2, §2.2.5); the
//! specification takes the MSI window as interrupts, through interrupt remapping rather than
//! translation, where it names it (§2.2.9), and lets ranges reserved for MSIs optionally be
//! translated as memory (§2.1.1).
//!
//! The model reads the tables as `PhysMem` holds them, as the processor wrote them. That holds
//! where the IOMMU snoops its reads: its device table reads with the Control register's Coherent
//! bit (MMIO 0018h, bit 10) set, which the driver keeps, and its page table walks with the entry's
//! SD clear, which `dte_unmodeled` requires. Otherwise software must make its table writes visible
//! to the IOMMU first.

use crate::addr::*;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::table::*;

pub mod cache;
pub mod event;
#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The IOMMU's registers and capabilities that translation reads.
pub struct AmdViRegs {
    /// The Device Table Base Address Register: the table's base in bits 51:12, and in bits 8:0 its
    /// size, one more than their value in 4-KByte pages.
    pub dev_tab: u64,
    /// The Exclusion Base Register: the range's enable (ExEn, bit 0), whether it applies to every
    /// device (Allow, bit 1), and the range's base in bits 51:12.
    pub excl_base: u64,
    /// The Exclusion Range Limit Register: the range's last page in bits 51:12.
    pub excl_limit: u64,
    /// The levels of host translation that the IOMMU supports: 4, 5, or 6, as the Extended Feature
    /// Register's HATS (bits 11:10) encodes 00b, 01b, or 10b. It bounds an entry's Mode and every
    /// Next Level.
    pub hats_levels: u64,
    /// HtAtsResv, Capability Offset 10h bit 22 (§3.2), which the IVRS reports in IVinfo bit 22
    /// (Table 88): the address translation range FD_FB00_0000h to FD_FBFF_FFFFh is reserved, and
    /// can't be translated. It resets clear. Software may write it while the capability block's
    /// Enable (Capability Offset 04h) is clear, and it's read-only once that is set. Where the
    /// IOMMU doesn't support ATS, it may be read-only throughout.
    pub ht_ats_resv: bool,
    /// Whether the implementation translates requests to the MSI window, FEE0_0000h to
    /// FEEF_FFFFh, as memory, rather than taking them as interrupts. *Reading:* no register
    /// reports it (§2.1.1, §2.2.9).
    pub msi_as_memory: bool,
    /// GTEn, the Control Register's (MMIO 0018h) bit 16: guest translation is enabled, and only
    /// then does the IOMMU process a request's PASID TLP prefix (§2.2.7.7). It resets clear, and
    /// software can set it only where the IOMMU supports guest translation (GTSup, MMIO 0030h bit
    /// 4).
    pub gt_en: bool,
}

/// A device table entry's first 128 bits, which address translation uses (§2.2.2.1): `lo` holds
/// bits 63:0, and `hi` bits 127:64.
pub struct Dte {
    pub lo: u64,
    pub hi: u64,
}

/// V, bit 0: the entry's bits 127:1 are valid. Without it, the IOMMU forwards requests
/// untranslated.
pub open spec fn dte_v(d: Dte) -> bool {
    bit(d.lo, 0)
}

/// TV, bit 1: the translation fields (Mode, the root pointer, IR, and IW) are valid.
pub open spec fn dte_tv(d: Dte) -> bool {
    bit(d.lo, 1)
}

/// Mode, bits 11:9: 0 for no translation, or the depth of the host page tables, 1 to 6.
pub open spec fn dte_mode(d: Dte) -> u64 {
    bits(d.lo, 11, 9)
}

/// The permissions of the entry itself: IR (bit 61) and IW (bit 62).
pub open spec fn dte_perms(d: Dte) -> Perms {
    Perms { read: bit(d.lo, 61), write: bit(d.lo, 62), execute: false }
}

/// The domain ID, bits 79:64, which tags the IOMMU's caches.
pub open spec fn dte_domain(d: Dte) -> u64 {
    bits(d.hi, 15, 0)
}

/// I, bit 96: the device may issue pretranslated requests and translation requests.
pub open spec fn dte_iotlb(d: Dte) -> bool {
    bit(d.hi, 32)
}

/// IoCtl, bits 100:99: port I/O is aborted (00b), forwarded (01b), or translated as memory (10b);
/// 11b is reserved.
pub open spec fn dte_ioctl(d: Dte) -> u64 {
    bits(d.hi, 36, 35)
}

/// EX, bit 103: requests to the exclusion range bypass translation and checks.
pub open spec fn dte_ex(d: Dte) -> bool {
    bit(d.hi, 39)
}

/// SysMgt, bits 105:104: requests to the system management range are aborted (00b), forwarded
/// (01b, or INTx messages alone with 10b), or translated as memory (11b).
pub open spec fn dte_sysmgt(d: Dte) -> u64 {
    bits(d.hi, 41, 40)
}

/// SD, bit 102: the IOMMU's walks of the device's tables aren't snooped, so software must make its
/// table writes visible to them itself.
pub open spec fn dte_sd(d: Dte) -> bool {
    bit(d.hi, 38)
}

/// Whether a valid entry sets a bit that the model doesn't cover: the reserved bits 3:2 and 63,
/// and IoCtl's reserved encoding 11b, which the IOMMU reports (Table 43); the fields of optional
/// features, which it doesn't use: CXLMemAttr and HAD (bits 8:4), PPR, GPRP, GIoV, GV, GLX, and the
/// GCR3 table root pointer (bits 60:52, 95:80, and 127:107), and SATS (bit 106); and SD (bit 102),
/// whose unsnooped walks may read stale tables.
pub open spec fn dte_unmodeled(d: Dte) -> bool {
    ||| d.lo & (mask(8, 2) | mask(60, 52) | mask(63, 63)) != 0
    ||| d.hi & (mask(31, 16) | mask(63, 42)) != 0
    ||| dte_ioctl(d) == 3
    ||| dte_sd(d)
}

/// The number of entries in the device table, 32 bytes each: 128 per 4-KByte page.
pub open spec fn dev_tab_entries(regs: AmdViRegs) -> u64 {
    ((bits(regs.dev_tab, 8, 0) + 1) * 128) as u64
}

/// The entry for device `device_id`, or `None` if it's beyond the end of the table, where the
/// IOMMU aborts every request from the device (§2.1.3.1, §2.2.2).
pub open spec fn dte(mem: PhysMem, regs: AmdViRegs, device_id: u16) -> Option<Dte> {
    let at = (regs.dev_tab & mask(51, 12)) + 32 * (device_id as u64);
    if (device_id as u64) < dev_tab_entries(regs) {
        Some(Dte { lo: mem(at as u64), hi: mem((at + 8) as u64) })
    } else {
        None
    }
}

/// What an I/O page table entry grants, as its IR (bit 61) and IW (bit 62).
pub open spec fn io_entry_perms(entry: u64) -> Perms {
    Perms { read: bit(entry, 61), write: bit(entry, 62), execute: false }
}

/// A translation of a page of DMA addresses.
pub struct IoTranslation {
    pub page: PhysAddr,
    pub size: PageSize,
    /// The permissions of the entry and of every table entry used, ANDed.
    pub perms: Perms,
}

/// The result of a host page table walk: a translation, an I/O page fault, which aborts the
/// request (§2.5.3), or a case that the model leaves open.
pub enum IoWalk {
    Translated(IoTranslation),
    Fault,
    Open,
}

/// Whether `addr`'s bits for levels `low` to `high`, inclusive, are all zero: a walk that skips
/// those levels requires it (§2.2.3).
pub open spec fn skipped_zero(addr: DmaAddr, low: nat, high: nat) -> bool {
    low > high || (addr >> level_shift(low)) & mask((9 * (high - low + 1) - 1) as u64, 0) == 0
}

/// The walk of `addr` that continues in the table at `table`, at `level` (1 to 5), with the
/// permissions of the entries above it (§2.2.3, Table 44). An entry faults if it isn't present (PR,
/// bit 0 clear) or sets a reserved bit (bits 56:52 of a page entry, 60:52 of a directory entry);
/// a page entry's bits 58:57, which tiered memory page migration may use, are left open. Next Level
/// (bits 11:9) 0 makes the entry a page entry of the level's size, here 4 KBytes to 1 GByte, whose
/// address must be aligned to it; 7 makes it a page entry whose size its address encodes; any
/// other value names the next table's level, which must be below `level` and within HATS, and the
/// address bits of the levels skipped must be zero, their permissions counting as granted.
pub open spec fn io_walk_from(
    mem: PhysMem,
    regs: AmdViRegs,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
) -> IoWalk
    decreases level,
{
    let entry = mem(entry_addr(table, addr, level));
    let next = bits(entry, 11, 9) as nat;
    let perms = perms.and(io_entry_perms(entry));
    if level == 0 || level > 5 || !bit(entry, 0) {
        IoWalk::Fault
    } else if next == 7 {
        IoWalk::Open
    } else if next == 0 {
        let size = PageSize::from_level(level);
        if level > 3 || entry & mask(58, 57) != 0 {
            IoWalk::Open
        } else if entry & mask(56, 52) != 0 || (level > 1 && entry & mask(
            (size.shift() - 1) as u64,
            12,
        ) != 0) {
            IoWalk::Fault
        } else {
            IoWalk::Translated(IoTranslation { page: entry & mask(51, size.shift()), size, perms })
        }
    } else if entry & mask(60, 52) != 0 || next >= level || next as u64 > regs.hats_levels
        || !skipped_zero(addr, (next + 1) as nat, (level - 1) as nat) {
        IoWalk::Fault
    } else {
        io_walk_from(mem, regs, addr, next, entry & mask(51, 12), perms)
    }
}

/// The walk of `addr` through the host page tables of an entry with translation on, Mode 1 to 7:
/// Mode 7 is reserved, and a Mode beyond HATS invalid, and both fault; six levels are left open;
/// and address bits above the root table's level must be zero (§2.2.3, Table 44).
pub open spec fn io_walk(mem: PhysMem, regs: AmdViRegs, d: Dte, addr: DmaAddr) -> IoWalk {
    let levels = dte_mode(d) as nat;
    if levels == 7 || levels as u64 > regs.hats_levels {
        IoWalk::Fault
    } else if levels == 6 {
        IoWalk::Open
    } else if addr >> (12 + 9 * levels) as u64 != 0 {
        IoWalk::Fault
    } else {
        io_walk_from(mem, regs, addr, levels, d.lo & mask(51, 12), dte_perms(d))
    }
}

/// The special ranges of FD_0000_0000h to FF_FFFF_FFFFh that a request's address may fall in
/// (Table 3): the reserved interrupt range below FD_F800_0000h, the interrupt range up to
/// FD_F8FF_FFFFh, the system management range FD_F910_0000h to FD_F91F_FFFFh, the address
/// translation range FD_FB00_0000h to FD_FBFF_FFFFh, which HtAtsResv reserves, and the port I/O
/// range FD_FC00_0000h to FD_FDFF_FFFFh. The rest of FD_0000_0000h to FF_FFFF_FFFFh goes through
/// the page tables like memory.
pub enum SpecialRange {
    ReservedInterrupt,
    Interrupt,
    SystemManagement,
    AddressTranslation,
    PortIo,
}

/// The special range that `addr` falls in.
pub open spec fn special_range(addr: DmaAddr) -> Option<SpecialRange> {
    if 0xfd_0000_0000 <= addr < 0xfd_f800_0000 {
        Some(SpecialRange::ReservedInterrupt)
    } else if 0xfd_f800_0000 <= addr < 0xfd_f900_0000 {
        Some(SpecialRange::Interrupt)
    } else if 0xfd_f910_0000 <= addr < 0xfd_f920_0000 {
        Some(SpecialRange::SystemManagement)
    } else if 0xfd_fb00_0000 <= addr < 0xfd_fc00_0000 {
        Some(SpecialRange::AddressTranslation)
    } else if 0xfd_fc00_0000 <= addr < 0xfd_fe00_0000 {
        Some(SpecialRange::PortIo)
    } else {
        None
    }
}

/// The kind of a DMA request.
pub enum AmdDmaKind {
    Read,
    Write,
    /// An atomic operation, which needs both read and write permission (§2.1.4.12).
    Atomic,
}

/// A DMA request.
pub struct AmdDmaRequest {
    pub device_id: u16,
    pub addr: DmaAddr,
    pub kind: AmdDmaKind,
    /// A pretranslated request, whose address a device's IOTLB already translated.
    pub pretranslated: bool,
    /// The request's first TLP prefix is a PASID TLP prefix, whether or not that prefix marks its
    /// PASID valid (PNP, Table 33).
    pub pasid: bool,
}

/// What a DMA request does.
pub enum AmdDmaOutcome {
    /// It reaches this address untranslated or translated, unchecked further: memory, or what
    /// else the address names.
    Access(PhysAddr),
    /// It accesses no memory: the IOMMU forwards it as an interrupt, which interrupt remapping may
    /// still abort, as a system management message, or as a port I/O access, or, under SysMgt 10b,
    /// aborts a write that isn't an INTx message.
    Message,
    /// It's aborted, and may be logged.
    Blocked,
}

/// Whether permissions `perms` allow a request of `kind`. A zero-byte read, which the IOMMU lets
/// through where the page allows reads or writes and whose data it obscures (§2.1.4.1), is left
/// out: the model counts every read as needing read permission.
pub open spec fn amd_dma_allows(perms: Perms, kind: AmdDmaKind) -> bool {
    match kind {
        AmdDmaKind::Read => perms.read,
        AmdDmaKind::Write => perms.write,
        AmdDmaKind::Atomic => perms.read && perms.write,
    }
}

/// Whether `addr` is in the exclusion range that `regs` enable for entry `d`: ExEn, and Allow or
/// the entry's EX, with the range from the base's page to the limit's page, inclusive.
pub open spec fn excluded(regs: AmdViRegs, d: Dte, addr: DmaAddr) -> bool {
    &&& bit(regs.excl_base, 0)
    &&& bit(regs.excl_base, 1) || dte_ex(d)
    &&& regs.excl_base & mask(51, 12) <= addr <= (regs.excl_limit & mask(51, 12)) | 0xfff
}

/// The outcome of a request to a special range from a device with valid entry `d`, on an IOMMU
/// with registers `regs`, or `None` where the model leaves it open (§2.5.9, Tables 7 and 64): the
/// reserved interrupt range aborts; the interrupt range takes writes as interrupts; SysMgt 01b and
/// IoCtl 01b forward writes and port I/O, SysMgt 00b and IoCtl 00b abort, and SysMgt 11b and IoCtl
/// 10b translate them as memory (`None` here, for `outcome` to walk); and the address translation
/// range aborts where HtAtsResv reserves it, and is translated as memory otherwise (`None` here
/// too). SysMgt 10b forwards a write that is an INTx message and aborts any other, which the model
/// gives as `Message`, since neither reaches memory. Under SysMgt 01b and 10b, reads and
/// non-posted requests, atomics included, abort, as they do in the reserved address translation
/// range. IoCtl's reserved 11b makes the entry one that `dte_unmodeled` leaves open. The interrupt
/// range's outcome assumes that the entry's interrupt controls, IV and IntCtl in its bits 255:128,
/// which `Dte` doesn't hold, aren't Table 9's undefined IntCtl 11b with IV set.
pub open spec fn special_outcome(
    regs: AmdViRegs,
    d: Dte,
    range: SpecialRange,
    kind: AmdDmaKind,
) -> Option<AmdDmaOutcome> {
    let write = kind is Write;
    match range {
        SpecialRange::ReservedInterrupt => Some(AmdDmaOutcome::Blocked),
        SpecialRange::Interrupt => Some(
            if write {
                AmdDmaOutcome::Message
            } else {
                AmdDmaOutcome::Blocked
            },
        ),
        SpecialRange::SystemManagement => if dte_sysmgt(d) == 3 {
            None
        } else if dte_sysmgt(d) != 0 && write {
            Some(AmdDmaOutcome::Message)
        } else {
            Some(AmdDmaOutcome::Blocked)
        },
        SpecialRange::AddressTranslation => if regs.ht_ats_resv {
            Some(AmdDmaOutcome::Blocked)
        } else {
            None
        },
        SpecialRange::PortIo => if dte_ioctl(d) == 1 {
            Some(AmdDmaOutcome::Message)
        } else if dte_ioctl(d) == 2 {
            None
        } else {
            Some(AmdDmaOutcome::Blocked)
        },
    }
}

/// Whether a request to special range `range` from a device with entry `d`, on an IOMMU with
/// registers `regs`, goes through the page tables like memory: outside the reserved and interrupt
/// ranges, by SysMgt 11b or IoCtl 10b, or in the address translation range without HtAtsResv.
pub open spec fn special_translated(regs: AmdViRegs, d: Dte, range: SpecialRange) -> bool {
    ||| range is SystemManagement && dte_sysmgt(d) == 3
    ||| range is AddressTranslation && !regs.ht_ats_resv
    ||| range is PortIo && dte_ioctl(d) == 2
}

/// Whether `addr` is in the MSI window, FEE0_0000h to FEEF_FFFFh, that an IOMMU with registers
/// `regs` takes as interrupts, as it does the interrupt range (`msi_as_memory` clear).
pub open spec fn msi_interrupt(regs: AmdViRegs, addr: DmaAddr) -> bool {
    addr >> 20 == 0xfee && !regs.msi_as_memory
}

/// The outcome of request `req` to the IOMMU, or `None` where the model leaves it open (§2.1,
/// §2.2.2, §2.2.3, §2.2.7.7, §2.5.9, Tables 5, 8, 44, 50, and 64): a device beyond the device table
/// is blocked, and any other has the outcome that `outcome_with` gives for its entry and the walk
/// of its address.
pub open spec fn outcome(mem: PhysMem, regs: AmdViRegs, req: AmdDmaRequest) -> Option<
    AmdDmaOutcome,
> {
    match dte(mem, regs, req.device_id) {
        None => Some(AmdDmaOutcome::Blocked),
        Some(d) => outcome_with(regs, d, req, io_walk(mem, regs, d, req.addr)),
    }
}

/// The outcome of request `req` from a device whose device table entry is `d`, where `walk` is
/// what the host page tables give for the request's address, or `None` where the model leaves it
/// open:
/// - with V clear, a request that is neither pretranslated nor tagged with a PASID reaches its
///   address untranslated, and the others are left open, the specification not saying whether the
///   entry or the request decides first (Tables 5, 8, and 64);
/// - with V set, a request with a PASID TLP prefix is blocked while guest translation is off
///   (`gt_en` clear), in every address range and whatever the entry sets, unless the exclusion
///   range covers it: the IOMMU then doesn't process the prefix, and aborts the request as invalid
///   (§2.2.7.7, §2.5.9, Tables 50 and 64). Table 3's special ranges apply only to requests without
///   the prefix (§2.1.2), and an interrupt with a PASID is aborted too (§2.5.3, Table 44). The
///   exclusion range's test exempts only requests whose prefix carries a valid PASID (MMIO 0020h),
///   and the specification doesn't say whether that test or the prefix decides first for the
///   others, so the model, which doesn't tell the two apart, leaves a request with the prefix to
///   that range open. With `gt_en` set, the request is left open: guest translation may serve it
///   (TV and GV), and otherwise, for a prefix without a valid PASID (PNP set) or on a
///   pretranslated request, §2.2.7.7 has the IOMMU ignore the PASID while Tables 5 and 50 abort
///   the request;
/// - with V set, any other request from an entry that sets a bit outside the model is left open; a
///   request to the interrupt range, or to the MSI window where the IOMMU takes it as interrupts
///   (`msi_interrupt`), has the outcome that `special_outcome` gives for the interrupt range,
///   pretranslated or not, since interrupt remapping ignores that (§2.1.4.2), unless the exclusion
///   range covers it too, which is left open as for the other special ranges; a pretranslated
///   request otherwise reaches its address if the entry sets I, and is blocked otherwise, the
///   other special ranges not applying to it, but one to the exclusion range without I is left
///   open, the specification not saying which check comes first; a request to the exclusion range
///   reaches its address untranslated; one to another special range has the outcome that
///   `special_outcome` gives, if any; and one that needs translation, the MSI window's included
///   where the IOMMU takes it as memory, is blocked without TV, reaches its address with Mode 0 if
///   IR and IW allow it, and otherwise goes through `walk`, and reaches the translated address if
///   every entry used allows it.
pub open spec fn outcome_with(regs: AmdViRegs, d: Dte, req: AmdDmaRequest, walk: IoWalk) -> Option<
    AmdDmaOutcome,
> {
    let range = special_range(req.addr);
    if !dte_v(d) {
        if req.pretranslated || req.pasid {
            None
        } else {
            Some(AmdDmaOutcome::Access(req.addr))
        }
    } else if req.pasid {
        if regs.gt_en || excluded(regs, d, req.addr) {
            None
        } else {
            Some(AmdDmaOutcome::Blocked)
        }
    } else if dte_unmodeled(d) {
        None
    } else if range == Some(SpecialRange::Interrupt) || msi_interrupt(regs, req.addr) {
        if excluded(regs, d, req.addr) {
            None
        } else {
            special_outcome(regs, d, SpecialRange::Interrupt, req.kind)
        }
    } else if req.pretranslated {
        if dte_iotlb(d) {
            Some(AmdDmaOutcome::Access(req.addr))
        } else if excluded(regs, d, req.addr) {
            None
        } else {
            Some(AmdDmaOutcome::Blocked)
        }
    } else if excluded(regs, d, req.addr) && range is Some {
        None
    } else if excluded(regs, d, req.addr) {
        Some(AmdDmaOutcome::Access(req.addr))
    } else if range is Some && !special_translated(regs, d, range->0) {
        special_outcome(regs, d, range->0, req.kind)
    } else if !dte_tv(d) {
        Some(AmdDmaOutcome::Blocked)
    } else if dte_mode(d) == 0 {
        Some(
            if amd_dma_allows(dte_perms(d), req.kind) {
                AmdDmaOutcome::Access(req.addr)
            } else {
                AmdDmaOutcome::Blocked
            },
        )
    } else {
        match walk {
            IoWalk::Translated(t) => Some(
                if amd_dma_allows(t.perms, req.kind) {
                    AmdDmaOutcome::Access(t.page | t.size.offset(req.addr))
                } else {
                    AmdDmaOutcome::Blocked
                },
            ),
            IoWalk::Fault => Some(AmdDmaOutcome::Blocked),
            IoWalk::Open => None,
        }
    }
}

} // verus!
