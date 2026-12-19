// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The entries of an AMD IOMMU's event log that hv reads (48882 rev 3.11, §2.5): what each entry
//! reports of the events that a device's request can cause, with the device, the address, the
//! access, and the reason, which hv logs as it logs VT-d's faults. The IOMMU writes each event as
//! one 16-byte entry of the event log, a ring of entries in system memory, then moves the log's
//! tail pointer past it, and software reads the entries from the head pointer up to the tail (§2.5,
//! §3.4.15).
//!
//! Of the events of Table 42, five come from a device's request that the IOMMU refuses, or can't
//! translate, while the features that hv leaves off stay off: ILLEGAL_DEV_TABLE_ENTRY, where the
//! device's entry is malformed (§2.5.2); IO_PAGE_FAULT, where translation, a permission check, or
//! interrupt remapping refuses it (§2.5.3); DEV_TAB_HARDWARE_ERROR and PAGE_TAB_HARDWARE_ERROR,
//! where the IOMMU's access to the device table or to a page table fails (§2.5.4, §2.5.5); and
//! INVALID_DEVICE_REQUEST, where the device may not make the request at all (§2.5.9). The model
//! decodes their fields that hv reports. It takes every other entry as it is: the command buffer's
//! errors, IOTLB_INV_TIMEOUT, and the events of the features that hv leaves off, among them
//! INVALID_PPR_REQUEST, which a device's page request logs while PPR is off, SNP's RMP_PAGE_FAULT,
//! and the enhanced INVALID_DEVICE_REQUEST of SEV-TIO's fenced guests (§2.5.9.1). The docs restate
//! the specification in their own words.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The EventCodes of the events that a device's request can cause (Table 42; §2.5.2 to §2.5.5 and
/// §2.5.9): an entry holds its EventCode in bits 63:60 (Figure 54). Code 0000b is reserved.
pub const ILLEGAL_DEV_TABLE_ENTRY: u64 = 0b0001;

pub const IO_PAGE_FAULT: u64 = 0b0010;

pub const DEV_TAB_HARDWARE_ERROR: u64 = 0b0011;

pub const PAGE_TAB_HARDWARE_ERROR: u64 = 0b0100;

pub const INVALID_DEVICE_REQUEST: u64 = 0b1000;

/// What the request that caused an event was, as the entry's TR (bit 56), I (bit 51), and RW
/// (bit 53) give it. *Reading:* the specification doesn't say what TR and I both set mean, and the
/// model takes the request as a translation request then.
pub enum AmdViAccess {
    /// A translation request (TR set).
    Translation,
    /// An interrupt request (TR clear, I set).
    Interrupt,
    /// A memory request (TR and I clear): a write (`Some(true)`, RW set) or a read (`Some(false)`,
    /// RW clear), or either (`None`) where the event's RW isn't meaningful.
    Memory(Option<bool>),
}

/// What an event log entry reports (§2.5, Figure 54). In the five events that a device's request
/// causes, bits 15:0 hold the DeviceID of the device that sent it, and bits 127:64 the event's
/// address. Some of those events reserve the address's low bits: 1:0 for ILLEGAL_DEV_TABLE_ENTRY,
/// and 3:0 for DEV_TAB_HARDWARE_ERROR. For PAGE_TAB_HARDWARE_ERROR, Table 60 reserves 3:0 and
/// Figure 58 only 2:0. *Reading:* the model takes all of bits 127:64, as the IOMMU wrote them, so
/// it needn't pick.
pub enum AmdViEvent {
    /// ILLEGAL_DEV_TABLE_ENTRY (0001b; §2.5.2, Figure 55, Table 56): the device's entry sets a
    /// reserved bit (`reserved`, RZ, bit 55, set), or holds an invalid encoding (RZ clear: Table 56
    /// says an invalid level encoding, and Table 43's other causes are reserved encodings of
    /// IntTabLen, IoCtl, and IntCtl). `addr` is the address that the request accessed. RW is
    /// meaningful only for a memory request.
    IllegalDte { device: u16, addr: u64, access: AmdViAccess, reserved: bool },
    /// IO_PAGE_FAULT (0010b; §2.5.3, Figure 56, Table 57) at `addr`, the address that the request
    /// accessed. `present` is PR (bit 52): the request went to a page marked present, or an
    /// interrupt marked remapped. Only then are PE (bit 54), the request lacking the permission
    /// (`permission`), and RZ (bit 55), the fault coming from a reserved bit set (`reserved`) rather
    /// than from an invalid level, meaningful, and RW too, for a memory request.
    PageFault {
        device: u16,
        addr: u64,
        access: AmdViAccess,
        present: bool,
        permission: bool,
        reserved: bool,
    },
    /// DEV_TAB_HARDWARE_ERROR (0011b; §2.5.4, Figure 57, Table 59): the IOMMU's read of the device
    /// table at `addr`, a system physical address, failed, as Type (bits 58:57, Table 58) says:
    /// 01b for a master abort, 10b for a target abort, and 11b for a data error (00b is SNP's).
    /// RW is meaningful only for a memory request.
    DevTabError { device: u16, addr: u64, access: AmdViAccess, kind: u8 },
    /// PAGE_TAB_HARDWARE_ERROR (0100b; §2.5.5, Figure 58, Table 60): the IOMMU's access to the page
    /// table entry at `addr`, a system physical address, failed, as Type (bits 58:57, Table 58)
    /// says. RW is meaningful only for a memory request.
    PageTabError { device: u16, addr: u64, access: AmdViAccess, kind: u8 },
    /// INVALID_DEVICE_REQUEST (1000b; §2.5.9, Figure 62, Tables 64 and 65): the device may not make
    /// the request to `addr`, the address that it accessed or asked to translate, for the reason
    /// that Type (bits 59:57, Table 64) gives with TR (bit 56, `translation`). The entry has no RW
    /// and no I. With bit 55 set, Type's bit 3 in the enhanced format of SEV-TIO's fenced guests
    /// (§2.5.9.1), which hv doesn't enable, the entry is `Other`.
    InvalidRequest { device: u16, addr: u64, translation: bool, kind: u8 },
    /// An entry with any other EventCode, `code`, as the IOMMU wrote it, or an enhanced
    /// INVALID_DEVICE_REQUEST.
    Other { code: u8, lo: u64, hi: u64 },
}

/// The request of the event in the entry whose bits 63:0 are `lo`, where `rw` says whether the
/// event's RW is meaningful for a memory request.
pub open spec fn amdvi_access(lo: u64, rw: bool) -> AmdViAccess {
    if bit(lo, 56) {
        AmdViAccess::Translation
    } else if bit(lo, 51) {
        AmdViAccess::Interrupt
    } else if rw {
        AmdViAccess::Memory(Some(bit(lo, 53)))
    } else {
        AmdViAccess::Memory(None)
    }
}

/// What the event log entry whose bits 63:0 are `lo` and bits 127:64 are `hi` reports.
pub open spec fn amdvi_event(lo: u64, hi: u64) -> AmdViEvent {
    let code = bits(lo, 63, 60);
    let device = bits(lo, 15, 0) as u16;
    if code == ILLEGAL_DEV_TABLE_ENTRY {
        AmdViEvent::IllegalDte {
            device,
            addr: hi,
            access: amdvi_access(lo, true),
            reserved: bit(lo, 55),
        }
    } else if code == IO_PAGE_FAULT {
        AmdViEvent::PageFault {
            device,
            addr: hi,
            access: amdvi_access(lo, bit(lo, 52)),
            present: bit(lo, 52),
            permission: bit(lo, 54),
            reserved: bit(lo, 55),
        }
    } else if code == DEV_TAB_HARDWARE_ERROR {
        AmdViEvent::DevTabError {
            device,
            addr: hi,
            access: amdvi_access(lo, true),
            kind: bits(lo, 58, 57) as u8,
        }
    } else if code == PAGE_TAB_HARDWARE_ERROR {
        AmdViEvent::PageTabError {
            device,
            addr: hi,
            access: amdvi_access(lo, true),
            kind: bits(lo, 58, 57) as u8,
        }
    } else if code == INVALID_DEVICE_REQUEST && !bit(lo, 55) {
        AmdViEvent::InvalidRequest {
            device,
            addr: hi,
            translation: bit(lo, 56),
            kind: bits(lo, 59, 57) as u8,
        }
    } else {
        AmdViEvent::Other { code: code as u8, lo, hi }
    }
}

} // verus!
