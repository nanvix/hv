// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::testing::TestMemory;
use crate::translation::PageSize;

const P: u64 = 1;
const RW: u64 = 1 << 1;
const US: u64 = 1 << 2;
const PS: u64 = 1 << 7;
const XD: u64 = 1 << 63;
const LA: u64 = 0x9abc_d123;

fn controls(nxe: bool) -> Controls {
    let (la57, wp, smep, smap, page_1g, amd) = (false, true, false, false, false, false);
    Controls {
        la57,
        nxe,
        wp,
        smep,
        smap,
        maxphyaddr: 36,
        page_1g,
        amd,
    }
}

/// PDPTE registers with the page directory at 0x2000 in the one that `LA` selects, and a page
/// table at 0x3000 holding `pte` if `pde` references it.
fn map(pde: u64, pte: u64) -> ([u64; 4], TestMemory) {
    let mut pdptes = [0; 4];
    pdptes[(LA >> 30) as usize] = 0x2000 | P;
    let mut mem = TestMemory::default();
    mem.write(0x2000 + 8 * ((LA >> 21) & 0x1ff), pde);
    mem.write(0x3000 + 8 * ((LA >> 12) & 0x1ff), pte);
    (pdptes, mem)
}

#[test]
fn walks_reach_4k_and_2m_pages() {
    let (pdptes, mem) = map(0x3000 | P | RW | US, 0x8_1234_5000 | P | RW | US);
    let t = walk(&mem, &controls(true), &pdptes, LA).unwrap();
    assert_eq!((t.page, t.size), (0x8_1234_5000, PageSize::Size4K));
    let (pdptes, mem) = map(0x8_1220_0000 | PS | P | US, 0);
    let t = walk(&mem, &controls(true), &pdptes, LA).unwrap();
    assert_eq!((t.page, t.size), (0x8_1220_0000, PageSize::Size2M));
    assert!(!t.rights.writable && t.rights.user);
}

#[test]
fn rights_come_from_the_pde_and_the_pte() {
    let (pdptes, mem) = map(0x3000 | P | RW, 0x5000 | P | RW | US | XD);
    let rights = walk(&mem, &controls(true), &pdptes, LA).unwrap().rights;
    assert!(rights.writable && !rights.user && rights.execute_disable);
}

#[test]
fn walks_fault_where_the_model_does() {
    let (mut pdptes, mem) = map(0x3000 | P, 0x5000 | P);
    let c = controls(true);
    pdptes[(LA >> 30) as usize] = 0x2000;
    assert_eq!(walk(&mem, &c, &pdptes, LA), Err(Fault::NotPresent));
    pdptes[(LA >> 30) as usize] = 0x2000 | P | RW;
    assert_eq!(walk(&mem, &c, &pdptes, LA), Err(Fault::ReservedBit));
    let (pdptes, mem) = map(0x3000 | P, (1 << 52) | 0x5000 | P);
    assert_eq!(walk(&mem, &c, &pdptes, LA), Err(Fault::ReservedBit));
    let (pdptes, mem) = map(0x3000 | P, 0x5000 | P | XD);
    assert_eq!(
        walk(&mem, &controls(false), &pdptes, LA),
        Err(Fault::ReservedBit)
    );
    let (pdptes, mem) = map(0x20_2000 | PS | P, 0);
    assert_eq!(walk(&mem, &c, &pdptes, LA), Err(Fault::ReservedBit));
}

#[test]
fn unreadable_entries_stop_the_walk() {
    let (pdptes, mut mem) = map(0x3000 | P, 0x5000 | P);
    let pte = 0x3000 + 8 * ((LA >> 12) & 0x1ff);
    mem.hide(pte);
    assert_eq!(
        walk(&mem, &controls(true), &pdptes, LA),
        Err(Fault::Unreadable(pte))
    );
}
