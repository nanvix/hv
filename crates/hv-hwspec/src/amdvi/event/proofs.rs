// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the event log's entries: every event that a device's request causes names the
//! device and the address from the same bits, and the model reads QEMU's IO page faults.

use vstd::prelude::*;

use super::*;
use crate::bits::*;

verus! {

/// Whether the entry whose bits 63:0 are `lo` reports an event that a device's request causes:
/// its EventCode is one of the five, and it isn't an enhanced INVALID_DEVICE_REQUEST.
pub open spec fn request_code(lo: u64) -> bool {
    let code = bits(lo, 63, 60);
    ||| code == ILLEGAL_DEV_TABLE_ENTRY
    ||| code == IO_PAGE_FAULT
    ||| code == DEV_TAB_HARDWARE_ERROR
    ||| code == PAGE_TAB_HARDWARE_ERROR
    ||| code == INVALID_DEVICE_REQUEST && !bit(lo, 55)
}

/// The device and the address that event `e` names, if a device's request caused it.
pub open spec fn requester(e: AmdViEvent) -> Option<(u16, u64)> {
    match e {
        AmdViEvent::IllegalDte { device, addr, .. } => Some((device, addr)),
        AmdViEvent::PageFault { device, addr, .. } => Some((device, addr)),
        AmdViEvent::DevTabError { device, addr, .. } => Some((device, addr)),
        AmdViEvent::PageTabError { device, addr, .. } => Some((device, addr)),
        AmdViEvent::InvalidRequest { device, addr, .. } => Some((device, addr)),
        AmdViEvent::Other { .. } => None,
    }
}

/// Every event that a device's request causes names the DeviceID in the entry's bits 15:0 and the
/// address in its bits 127:64, and no other entry names a device.
pub proof fn lemma_requester(lo: u64, hi: u64)
    ensures
        requester(amdvi_event(lo, hi)) == if request_code(lo) {
            Some((bits(lo, 15, 0) as u16, hi))
        } else {
            None
        },
{
}

/// QEMU's AMD IOMMU logs a request that its walk refuses as an IO_PAGE_FAULT with I set, and with
/// the request's read or write permission in bits 48 and 49, where 48882 has GN and NX
/// (`amdvi_page_fault` in QEMU's hw/i386/amd_iommu.c), so the model reads the entries that it
/// writes for a read and for a write by DeviceID 0018h, edu's at 00:03.0 in hv's scenarios, as an
/// interrupt request's fault, at a page that isn't present, by that device, at the address.
pub proof fn lemma_qemu_page_fault(addr: u64)
    ensures
        amdvi_event(0x2009_0000_0000_0018, addr) == (AmdViEvent::PageFault {
            device: 0x18,
            addr,
            access: AmdViAccess::Interrupt,
            present: false,
            permission: false,
            reserved: false,
        }),
        amdvi_event(0x200a_0000_0000_0018, addr) == (AmdViEvent::PageFault {
            device: 0x18,
            addr,
            access: AmdViAccess::Interrupt,
            present: false,
            permission: false,
            reserved: false,
        }),
{
    assert(bits(0x2009_0000_0000_0018, 63, 60) == 2 && bits(0x2009_0000_0000_0018, 15, 0) == 0x18)
        by (compute);
    assert(!bit(0x2009_0000_0000_0018, 56) && bit(0x2009_0000_0000_0018, 51)) by (compute);
    assert(!bit(0x2009_0000_0000_0018, 52) && !bit(0x2009_0000_0000_0018, 54)) by (compute);
    assert(!bit(0x2009_0000_0000_0018, 55)) by (compute);
    assert(bits(0x200a_0000_0000_0018, 63, 60) == 2 && bits(0x200a_0000_0000_0018, 15, 0) == 0x18)
        by (compute);
    assert(!bit(0x200a_0000_0000_0018, 56) && bit(0x200a_0000_0000_0018, 51)) by (compute);
    assert(!bit(0x200a_0000_0000_0018, 52) && !bit(0x200a_0000_0000_0018, 54)) by (compute);
    assert(!bit(0x200a_0000_0000_0018, 55)) by (compute);
}

} // verus!
