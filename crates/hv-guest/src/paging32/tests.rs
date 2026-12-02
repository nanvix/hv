// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::testing::TestMemory;

const P: u64 = 1;
const RW: u64 = 1 << 1;
const US: u64 = 1 << 2;
const PS: u64 = 1 << 7;
const LA: u64 = 0x9abc_d123;
/// The PDE for `LA` sits in the low half of its 8-byte word, and the PTE in the high half.
const PDE: u64 = 0x1000 + 4 * (LA >> 22);
const PTE: u64 = 0x2000 + 4 * ((LA >> 12) & 0x3ff);

/// Writes the 4-byte `value` at the 4-byte-aligned `gpa`.
fn write32(mem: &mut TestMemory, gpa: u64, value: u64) {
    let word = mem.read_u64(gpa & !7).unwrap();
    let word = if gpa & 4 == 0 {
        (word & !0xffff_ffff) | value
    } else {
        (word & 0xffff_ffff) | (value << 32)
    };
    mem.write(gpa & !7, word);
}

/// A page directory at 0x1000 with `pde` for `LA`, and a page table at 0x2000 with `pte`.
fn map(pde: u64, pte: u64) -> TestMemory {
    let mut mem = TestMemory::default();
    write32(&mut mem, PDE, pde);
    write32(&mut mem, PTE, pte);
    mem
}

#[test]
fn walks_reach_4k_pages() {
    let mem = map(0x2000 | P | RW, 0x5000 | P | RW | US);
    let t = walk(&mem, false, false, 36, 0x1000, LA).unwrap();
    assert_eq!((t.page, t.size), (0x5000, PageSize::Size4K));
    assert!(t.rights.writable && !t.rights.user && !t.rights.execute_disable);
}

#[test]
fn pse_maps_4m_pages_above_4g_with_pse36() {
    let pde = 0x0040_0000 | (2 << 13) | PS | P | RW | US;
    let mem = map(pde, 0);
    let t = walk(&mem, true, true, 36, 0x1000, LA).unwrap();
    assert_eq!((t.page, t.size), (0x2_0040_0000, PageSize::Size4M));
    assert_eq!(
        walk(&mem, true, false, 36, 0x1000, LA),
        Err(Fault::ReservedBit)
    );
    assert_eq!(
        walk(&mem, false, true, 36, 0x1000, LA),
        Err(Fault::NotPresent)
    );
    let wide = map(pde | (1 << 17), 0);
    assert_eq!(
        walk(&wide, true, true, 36, 0x1000, LA),
        Err(Fault::ReservedBit)
    );
    assert!(walk(&wide, true, true, 40, 0x1000, LA).is_ok());
}

#[test]
fn walks_fault_where_entries_are_absent_or_unreadable() {
    assert_eq!(
        walk(&map(0x2000, 0), false, false, 36, 0x1000, LA),
        Err(Fault::NotPresent)
    );
    assert_eq!(
        walk(&map(0x2000 | P, 0x5000), false, false, 36, 0x1000, LA),
        Err(Fault::NotPresent)
    );
    let mut mem = map(0x2000 | P, 0x5000 | P);
    mem.hide(PTE & !7);
    assert_eq!(
        walk(&mem, false, false, 36, 0x1000, LA),
        Err(Fault::Unreadable(PTE & !7))
    );
}
