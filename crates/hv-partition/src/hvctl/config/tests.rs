// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Linux 6.18's accesses to hv-ctl's configuration space, in its order, from enumeration to MSI-X's
//! setup.

use super::*;

/// The register window, 8-KByte aligned, and the MSI-X table's size.
const WINDOW: u64 = 0x7ffe_c000;
const N: u16 = 4;

/// Enumeration (`pci_setup_device`, `pci_read_bases`), the capability walk, and `pci_msix_init`.
#[test]
fn reads_as_linux_enumerates_it() {
    let c = Config::new(WINDOW, N);
    assert_eq!(c.read(0x00, 4), 0x6876_1414);
    assert_eq!(c.read(0x08, 4), 0x0880_0001);
    // A single-function type 0 header, its subsystem IDs, and no INTx pin.
    assert_eq!(c.read(0x0e, 1), 0);
    assert_eq!([c.read(0x2c, 2), c.read(0x2e, 2)], [0x1414, 0x6876]);
    assert_eq!(c.read(0x3d, 1), 0);
    // The capability list holds MSI-X alone, with its table and PBA in BAR0, and Enable clear.
    assert_eq!(c.read(0x06, 2), 0x10);
    assert_eq!(c.read(0x34, 1), 0x40);
    assert_eq!(c.read(0x40, 2), 0x0011);
    assert_eq!(c.read(0x42, 2), u32::from(N - 1));
    assert_eq!([c.read(0x44, 4), c.read(0x48, 4)], [0, 0x1000]);
    // No extended capabilities.
    assert_eq!([c.read(0x100, 4), c.read(0xffc, 4)], [0, 0]);
}

/// `__pci_size_bars`, one doubleword at a time with decoding off: BAR0 answers its size, the
/// other BARs and the expansion ROM answer 0, and each takes its original value back.
#[test]
fn sizes_bar0_as_linux_does() {
    let mut c = Config::new(WINDOW, N);
    assert_eq!(c.read(0x04, 2), 0);
    let sizes = [
        (0x10, u32::MAX, 0xffff_e004),
        (0x14, u32::MAX, u32::MAX),
        (0x18, u32::MAX, 0),
        (0x1c, u32::MAX, 0),
        (0x20, u32::MAX, 0),
        (0x24, u32::MAX, 0),
        (0x30, 0xffff_f800, 0),
    ];
    for (offset, mask, size) in sizes {
        let original = c.read(offset, 4);
        c.write(offset, 4, mask);
        assert_eq!(c.read(offset, 4), size, "{offset:#x}");
        c.write(offset, 4, original);
        assert_eq!(c.read(offset, 4), original, "{offset:#x}");
    }
    assert_eq!(c.read(0x10, 4), WINDOW as u32 | 4);
    assert_eq!(c.read(0x14, 4), 0);
}

/// `pci_enable_device_mem`, `pci_set_master` with `pcibios_set_master`'s latency timer, and
/// `msix_capability_init`'s writes: the bits that the contract keeps stay, and the others don't.
#[test]
fn keeps_what_linux_sets() {
    let mut c = Config::new(WINDOW, N);
    c.write(0x04, 2, c.read(0x04, 2) | 0x2);
    assert_eq!(c.read(0x04, 2), 0x2);
    c.write(0x04, 2, c.read(0x04, 2) | 0x4);
    assert_eq!(c.read(0x04, 2), 0x6);
    assert_eq!(c.read(0x0d, 1), 0);
    c.write(0x0d, 1, 0x40);
    assert_eq!(c.read(0x0d, 1), 0);
    // MSI-X Enable and Function Mask together, the table size, then INTx Disable.
    c.write(0x42, 2, c.read(0x42, 2) | 0xc000);
    assert_eq!(c.read(0x42, 2), 0xc000 | u32::from(N - 1));
    assert_eq!(c.read(0x42, 2) & 0x7ff, u32::from(N - 1));
    c.write(0x04, 2, c.read(0x04, 2) | 0x400);
    assert_eq!(c.read(0x04, 2), 0x406);
    c.write(0x42, 2, c.read(0x42, 2) & !0x4000);
    assert_eq!(c.read(0x42, 2), 0x8000 | u32::from(N - 1));
    // Bytes reach their lanes; Status, the IDs, and the table size ignore writes.
    c.write(0x05, 1, 0);
    assert_eq!(c.read(0x04, 4), 0x0010_0006);
    c.write(0x0c, 1, 0x10);
    c.write(0x3c, 1, 0x0b);
    assert_eq!([c.read(0x0c, 4), c.read(0x3c, 4)], [0x10, 0x0b]);
    c.write(0x04, 4, u32::MAX);
    c.write(0x00, 4, 0);
    c.write(0x40, 4, 0x3fff_0000);
    assert_eq!(c.read(0x04, 4), 0x0010_0406);
    assert_eq!(c.read(0x00, 4), 0x6876_1414);
    assert_eq!(c.read(0x40, 4), 0x11 | u32::from(N - 1) << 16);
    assert_eq!(c.entries(), N);
}
