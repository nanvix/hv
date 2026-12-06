// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The device on Linux 6.18's reads through its ECAM range and its register window.

use super::*;

/// The ECAM range, 1-MiB-aligned, and the register window, 8-KiB-aligned.
const ECAM: u64 = 0xe010_0000;
const WINDOW: u64 = 0x7ffe_c000;

/// Accesses that the ranges don't take: 8 bytes or misaligned in the ECAM range, and 1 or 2 bytes
/// or misaligned in the window.
const REFUSED: [(u64, u8); 8] = [
    (ECAM, 8),
    (ECAM, 3),
    (ECAM + 1, 2),
    (ECAM + 2, 4),
    (WINDOW, 1),
    (WINDOW, 2),
    (WINDOW + 2, 4),
    (WINDOW + 4, 8),
];

/// Linux scans bus 0 of the segment: function 0 has hv-ctl's IDs and class, with Command clear,
/// and every other function reads all ones, at each width.
#[test]
fn has_function_0_alone() {
    let d = Device::new(ECAM, WINDOW, 3);
    let read = |addr, size| d.read(addr, size).unwrap();
    assert_eq!(
        [read(ECAM, 4), read(ECAM + 8, 4), read(ECAM + 4, 2)],
        [0x6876_1414, 0x0880_0001, 0]
    );
    for function in [ECAM + 0x1000, ECAM + 0x8000, ECAM + 0xf_f000] {
        assert_eq!(
            [
                read(function, 4),
                read(function + 4, 2),
                read(function + 0xd, 1)
            ],
            [0xffff_ffff, 0xffff, 0xff]
        );
    }
}

/// At reset, BAR0 holds the window, but Memory Space Enable is clear, so the window reads all
/// ones, as an address that nothing decodes.
#[test]
fn decodes_no_window_at_reset() {
    let d = Device::new(ECAM, WINDOW, 3);
    let read = |addr, size| d.read(addr, size).unwrap();
    assert_eq!(
        [read(ECAM + 0x10, 4), read(ECAM + 0x14, 4)],
        [WINDOW | 4, 0]
    );
    assert_eq!(
        [read(WINDOW + 12, 4), read(WINDOW + 0x1000, 8)],
        [0xffff_ffff, u64::MAX]
    );
}

/// hv refuses a read that the range doesn't take.
#[test]
fn refuses_what_the_ranges_dont_take() {
    let d = Device::new(ECAM, WINDOW, 3);
    for (addr, size) in REFUSED {
        assert_eq!(d.read(addr, size), Err(Refused), "{addr:#x}, {size}");
    }
}

/// Once Memory Space Enable is set, the window reads BAR0's registers, at both widths. With either
/// half of BAR0 holding another address, it reads all ones again.
#[test]
fn decodes_the_window_where_bar0_puts_it() {
    let mut d = Device::new(ECAM, WINDOW, 3);
    // pci_enable_device_mem.
    d.config.write(0x04, 2, 0x2);
    assert_eq!(d.read(WINDOW + 12, 4), Ok(1));
    assert_eq!(d.read(WINDOW + 8, 8), Ok(1 << 32));
    assert_eq!(d.read(WINDOW + 0x1000, 8), Ok(0));
    d.config.write(0x10, 4, 0x8000_0000);
    assert_eq!(d.read(WINDOW + 12, 4), Ok(0xffff_ffff));
    d.config.write(0x10, 4, WINDOW as u32);
    d.config.write(0x14, 4, 1);
    assert_eq!(d.read(WINDOW + 8, 8), Ok(u64::MAX));
    d.config.write(0x14, 4, 0);
    assert_eq!(d.read(WINDOW + 12, 4), Ok(1));
}
