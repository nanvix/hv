// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

#[test]
fn reaches_the_registers_in_the_window() {
    let mut page = [0u64; WINDOW as usize / 8];
    page[1] = 0x1122_3344_5566_7788;
    // SAFETY: `page` stands for a unit's first 4 KiB, and only `mmio` accesses it.
    let mmio = unsafe { Mmio::new(page.as_mut_ptr() as usize) };
    assert_eq!(mmio.read64(CAP), 0x1122_3344_5566_7788);
    mmio.write32(WINDOW as usize - 4, 7);
    assert_eq!(mmio.read32(WINDOW as usize - 4), 7);
}

#[test]
#[should_panic(expected = "no 4-byte VT-d register at 0x1")]
fn refuses_unaligned_registers() {
    let mut page = [0u64; WINDOW as usize / 8];
    // SAFETY: as above.
    let mmio = unsafe { Mmio::new(page.as_mut_ptr() as usize) };
    mmio.read32(1);
}

#[test]
#[should_panic(expected = "no 8-byte VT-d register at 0x1000")]
fn refuses_registers_outside_the_window() {
    let mut page = [0u64; WINDOW as usize / 8];
    // SAFETY: as above.
    let mmio = unsafe { Mmio::new(page.as_mut_ptr() as usize) };
    mmio.write64(WINDOW as usize, 0);
}
