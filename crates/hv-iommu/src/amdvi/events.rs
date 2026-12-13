// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The events that an AMD IOMMU writes into its event log, as hv decodes them (§2.5;
//! docs/architecture/boot.md, "AMD-Vi first"): what hv-hwspec's `amdvi::event` says that an
//! entry reports, which hv logs as it logs VT-d's faults.

use vstd::prelude::*;

use hv_hwspec::amdvi::event::{
    DEV_TAB_HARDWARE_ERROR, ILLEGAL_DEV_TABLE_ENTRY, INVALID_DEVICE_REQUEST, IO_PAGE_FAULT,
    PAGE_TAB_HARDWARE_ERROR,
};

#[cfg(verus_only)]
use hv_hwspec::amdvi::event::{amdvi_access, amdvi_event};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// What the request that caused an event was (hv-hwspec's `AmdViAccess`): a translation request,
/// an interrupt request, or a memory request, a write (`Some(true)`) or a read (`Some(false)`)
/// where the event says which.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    Translation,
    Interrupt,
    Memory(Option<bool>),
}

/// An event that an IOMMU logged (hv-hwspec's `AmdViEvent`): one of the five that a device's
/// request causes, with the device, the address, the request, and the reason, or any other entry
/// as it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    IllegalDte { device: u16, addr: u64, access: Access, reserved: bool },
    PageFault {
        device: u16,
        addr: u64,
        access: Access,
        present: bool,
        permission: bool,
        reserved: bool,
    },
    DevTabError { device: u16, addr: u64, access: Access, kind: u8 },
    PageTabError { device: u16, addr: u64, access: Access, kind: u8 },
    InvalidRequest { device: u16, addr: u64, translation: bool, kind: u8 },
    Other { code: u8, lo: u64, hi: u64 },
}

/// The request of the event in the entry whose bits 63:0 are `lo`, where `rw` says whether the
/// event's RW is meaningful for a memory request.
fn access(lo: u64, rw: bool) -> (a: Access)
    ensures
        a@ == amdvi_access(lo, rw),
{
    if lo & (1u64 << 56u64) != 0 {
        Access::Translation
    } else if lo & (1u64 << 51u64) != 0 {
        Access::Interrupt
    } else if rw {
        Access::Memory(Some(lo & (1u64 << 53u64) != 0))
    } else {
        Access::Memory(None)
    }
}

/// The event that the entry whose bits 63:0 are `lo` and bits 127:64 are `hi` reports.
pub fn decode(lo: u64, hi: u64) -> (e: Event)
    ensures
        e@ == amdvi_event(lo, hi),
{
    proof {
        proofs::lemma_fields(lo);
    }
    let code = lo >> 60u64;
    let device = (lo & 0xffff) as u16;
    if code == ILLEGAL_DEV_TABLE_ENTRY {
        Event::IllegalDte {
            device,
            addr: hi,
            access: access(lo, true),
            reserved: lo & (1u64 << 55u64) != 0,
        }
    } else if code == IO_PAGE_FAULT {
        let present = lo & (1u64 << 52u64) != 0;
        Event::PageFault {
            device,
            addr: hi,
            access: access(lo, present),
            present,
            permission: lo & (1u64 << 54u64) != 0,
            reserved: lo & (1u64 << 55u64) != 0,
        }
    } else if code == DEV_TAB_HARDWARE_ERROR {
        Event::DevTabError {
            device,
            addr: hi,
            access: access(lo, true),
            kind: ((lo >> 57u64) & 3) as u8,
        }
    } else if code == PAGE_TAB_HARDWARE_ERROR {
        Event::PageTabError {
            device,
            addr: hi,
            access: access(lo, true),
            kind: ((lo >> 57u64) & 3) as u8,
        }
    } else if code == INVALID_DEVICE_REQUEST && lo & (1u64 << 55u64) == 0 {
        Event::InvalidRequest {
            device,
            addr: hi,
            translation: lo & (1u64 << 56u64) != 0,
            kind: ((lo >> 57u64) & 7) as u8,
        }
    } else {
        Event::Other { code: code as u8, lo, hi }
    }
}

} // verus!
