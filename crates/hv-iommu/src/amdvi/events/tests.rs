// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

#[test]
fn decodes_the_events_that_a_devices_request_causes() {
    // A write by 00:03.0 to a present page that it may not write (PR, PE, and RW set).
    let lo = 2 << 60 | 1 << 54 | 1 << 53 | 1 << 52 | 0x18;
    let write = Event::PageFault {
        device: 0x18,
        addr: 0x1234_5678,
        access: Access::Memory(Some(true)),
        present: true,
        permission: true,
        reserved: false,
    };
    assert_eq!(decode(lo, 0x1234_5678), write);
    // RW means nothing for a page that isn't present.
    let absent = Event::PageFault {
        device: 0x18,
        addr: 0x7e000,
        access: Access::Memory(None),
        present: false,
        permission: false,
        reserved: false,
    };
    assert_eq!(decode(lo & !(0x5 << 52), 0x7e000), absent);
    // QEMU's IOMMU sets I in its IO page faults, and puts the access in bits 48 and 49.
    let qemu = Event::PageFault {
        device: 0x18,
        addr: 0x7e000,
        access: Access::Interrupt,
        present: false,
        permission: false,
        reserved: false,
    };
    assert_eq!(decode(0x2009_0000_0000_0018, 0x7e000), qemu);
    let illegal = Event::IllegalDte {
        device: 0xa0f3,
        addr: 0xfee0_0000,
        access: Access::Memory(Some(false)),
        reserved: true,
    };
    assert_eq!(decode(1 << 60 | 1 << 55 | 0xa0f3, 0xfee0_0000), illegal);
    // A target abort (Type 10b) of a translation request's device table read.
    let dev_tab = Event::DevTabError {
        device: 0x10,
        addr: 0x40_0200,
        access: Access::Translation,
        kind: 2,
    };
    assert_eq!(
        decode(3 << 60 | 2 << 57 | 1 << 56 | 0x10, 0x40_0200),
        dev_tab
    );
    // A data error (Type 11b) of a write's page table walk.
    let page_tab = Event::PageTabError {
        device: 0x18,
        addr: 0x5_0008,
        access: Access::Memory(Some(true)),
        kind: 3,
    };
    assert_eq!(
        decode(4 << 60 | 3 << 57 | 1 << 53 | 0x18, 0x5_0008),
        page_tab
    );
    // A read in the interrupt range (Type 000b), and a translation request in a special range
    // (Type 001b with TR).
    let read = Event::InvalidRequest {
        device: 0x18,
        addr: 0xfdf8_0000,
        translation: false,
        kind: 0,
    };
    assert_eq!(decode(8 << 60 | 0x18, 0xfdf8_0000), read);
    let translation = Event::InvalidRequest {
        device: 0x18,
        addr: 0xfdfc_0000,
        translation: true,
        kind: 1,
    };
    assert_eq!(
        decode(8 << 60 | 1 << 57 | 1 << 56 | 0x18, 0xfdfc_0000),
        translation
    );
}

#[test]
fn takes_any_other_entry_as_it_is() {
    // ILLEGAL_COMMAND_ERROR, and an enhanced INVALID_DEVICE_REQUEST (Type's bit 3, bit 55).
    let (lo, hi) = (5 << 60, 0x61_0010);
    assert_eq!(decode(lo, hi), Event::Other { code: 5, lo, hi });
    let lo = 8 << 60 | 1 << 55 | 0x18;
    assert_eq!(decode(lo, 0), Event::Other { code: 8, lo, hi: 0 });
}
