// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::alloc::{Layout, alloc_zeroed, dealloc};

use super::*;
use crate::mem::VtdMem;

const TABLE: Layout = match Layout::from_size_align(0x20_0000, 0x1000) {
    Ok(layout) => layout,
    Err(_) => panic!("table layout"),
};

/// The device table's 2 MBytes in host memory, at a 4-KByte-aligned host address.
struct Table(*mut u8);

impl Table {
    fn alloc() -> Table {
        // SAFETY: `TABLE` isn't zero-sized.
        let table = unsafe { alloc_zeroed(TABLE) };
        assert!(!table.is_null(), "out of memory");
        Table(table)
    }

    /// Word `w` of DeviceID `d`'s entry.
    fn word(&self, d: u64, w: u64) -> u64 {
        // SAFETY: the entry's 32 bytes lie in the table.
        unsafe { (self.0.add((32 * d + 8 * w) as usize) as *const u64).read_volatile() }
    }
}

impl Drop for Table {
    fn drop(&mut self) {
        // SAFETY: `alloc` allocated the table with `TABLE`.
        unsafe { dealloc(self.0, TABLE) }
    }
}

#[test]
fn every_device_goes_to_the_root_identity_domain_with_its_sysmgt() {
    let table = Table::alloc();
    let mut sysmgt = vec![0u8; ENTRIES as usize];
    sysmgt[0x10] = 1;
    sysmgt[0x1234] = 2;
    sysmgt[0xffff] = 3;
    // SAFETY: the table's frames are host memory, at offset 0, that only this test uses.
    let mem = unsafe { VtdMem::new(0, false) };
    let t = build(mem, table.0 as u64, 0x40_0000, &sysmgt);
    assert_eq!(t.base(), table.0 as u64);
    for d in [0, 0x10, 0x7f, 0x80, 0x1234, 0xfffe, 0xffff] {
        let entry = [0, 1, 2, 3].map(|w| table.word(d, w));
        let hi = (u64::from(sysmgt[d as usize]) << 40) | 1;
        assert_eq!(entry, [0x6000_0000_0040_0803, hi, 0, 0], "DeviceID {d:#x}");
    }
}
