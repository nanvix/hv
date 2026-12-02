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
const LA: u64 = 0x0000_7abc_def1_2345;
const ALL: [u64; 5] = [P | RW | US; 5];

fn controls(la57: bool) -> Controls {
    let (nxe, wp, smep, smap, page_1g) = (true, true, false, false, true);
    Controls {
        la57,
        nxe,
        wp,
        smep,
        smap,
        maxphyaddr: 46,
        page_1g,
    }
}

/// Maps `la` through tables at 0x1000, 0x2000, and so on, from level `top` down to `leaf_level`,
/// with `flags[level - 1]` in the entry at each level and `leaf` as the leaf entry.
fn map(top: u64, la: u64, leaf_level: u64, leaf: u64, flags: [u64; 5]) -> TestMemory {
    let mut mem = TestMemory::default();
    for level in leaf_level..=top {
        let table = 0x1000 * (top - level + 1);
        let index = (la >> (12 + 9 * (level - 1))) & 0x1ff;
        let next = if level == leaf_level {
            leaf
        } else {
            table + 0x1000
        };
        mem.write(table + 8 * index, next | flags[level as usize - 1]);
    }
    mem
}

fn walk4(mem: &TestMemory, c: Controls) -> Walk {
    walk(mem, &c, 0x1000, LA)
}

#[test]
fn walks_reach_pages_of_every_size() {
    let sizes = [
        (1, 0, PageSize::Size4K),
        (2, PS, PageSize::Size2M),
        (3, PS, PageSize::Size1G),
    ];
    for (level, ps, size) in sizes {
        let page = 0x8_4000_0000;
        let t = walk4(&map(4, LA, level, page | ps, ALL), controls(false)).unwrap();
        assert_eq!((t.page, t.size), (page, size));
        assert!(t.rights.writable && t.rights.user && !t.rights.execute_disable);
    }
    let mem = map(5, LA, 1, 0x5000, ALL);
    assert_eq!(walk4(&mem, controls(true)).unwrap().page, 0x5000);
}

#[test]
fn rights_combine_across_entries() {
    let flags = [P | RW, P | RW | US | XD, P | US, P | RW | US, 0];
    let rights = walk4(&map(4, LA, 1, 0x5000, flags), controls(false))
        .unwrap()
        .rights;
    assert!(!rights.writable && !rights.user && rights.execute_disable);
}

#[test]
fn walks_fault_where_the_model_does() {
    let missing = [P | RW | US, 0, P | RW | US, P | RW | US, 0];
    let mem = map(4, LA, 1, 0x5000, missing);
    assert_eq!(walk4(&mem, controls(false)), Err(Fault::NotPresent));
    let mem = map(4, LA, 1, 1 << 46, ALL);
    assert_eq!(walk4(&mem, controls(false)), Err(Fault::ReservedBit));
    let mem = map(4, LA, 1, 0x5000 | XD, ALL);
    let mut no_nxe = controls(false);
    no_nxe.nxe = false;
    assert_eq!(walk4(&mem, no_nxe), Err(Fault::ReservedBit));
    let mem = map(4, LA, 3, 0x4000_0000 | PS, ALL);
    let mut no_1g = controls(false);
    no_1g.page_1g = false;
    assert_eq!(walk4(&mem, no_1g), Err(Fault::ReservedBit));
    let mem = map(4, LA, 4, 0x4000_0000 | PS, ALL);
    assert_eq!(walk4(&mem, controls(false)), Err(Fault::ReservedBit));
}

#[test]
fn addresses_must_be_canonical_for_the_level_count() {
    let (la, beyond) = (0x00ff_8000_0000_0000, 0x0100_0000_0000_0000);
    let mem = map(5, la, 1, 0x5000, ALL);
    assert_eq!(
        walk(&mem, &controls(false), 0x1000, la),
        Err(Fault::NonCanonical)
    );
    assert_eq!(
        walk(&mem, &controls(true), 0x1000, la).unwrap().page,
        0x5000
    );
    assert_eq!(
        walk(&mem, &controls(true), 0x1000, beyond),
        Err(Fault::NonCanonical)
    );
}

#[test]
fn unreadable_entries_stop_the_walk() {
    let mut mem = map(4, LA, 1, 0x5000, ALL);
    let pdpte = 0x2000 + 8 * ((LA >> 30) & 0x1ff);
    mem.hide(pdpte);
    assert_eq!(walk4(&mem, controls(false)), Err(Fault::Unreadable(pdpte)));
}
