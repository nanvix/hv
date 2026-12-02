// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::vec;
use std::vec::Vec;

use super::{
    ENTRY_SIZE, Kind, Region, SETUP_E820_EXT, ZEROPAGE_COUNT, ZEROPAGE_TABLE, build, write_ext,
    write_zeropage,
};
use crate::bytes::{read_u32, read_u64};

const MIB: u64 = 1 << 20;

fn region(start: u64, end: u64, kind: Kind) -> Region {
    Region { start, end, kind }
}

/// The address, size, and type of the e820 entry at `at` in `b`.
fn entry(b: &[u8], at: usize) -> (u64, u64, u32) {
    (read_u64(b, at), read_u64(b, at + 8), read_u32(b, at + 16))
}

fn expected(r: &Region) -> (u64, u64, u32) {
    (r.start, r.end - r.start, r.kind.code())
}

/// A map of `n` touching 1 MiB regions that alternate between RAM and reserved memory.
fn alternating(n: u64) -> Vec<Region> {
    let kinds = [Kind::Ram, Kind::Reserved];
    (0..n)
        .map(|i| region(i * MIB, (i + 1) * MIB, kinds[i as usize % 2]))
        .collect()
}

#[test]
fn merges_touching_regions_of_one_kind() {
    let regions = [
        region(0, 0x9_f000, Kind::Ram),
        region(0x9_f000, 0x10_0000, Kind::Reserved),
        region(MIB, 2 * MIB, Kind::Ram),
        region(2 * MIB, 3 * MIB, Kind::Ram),
        region(3 * MIB, 4 * MIB, Kind::Reserved),
        region(4 * MIB, 5 * MIB, Kind::Reserved),
        region(6 * MIB, 7 * MIB, Kind::Reserved),
        region(7 * MIB, 8 * MIB, Kind::Acpi),
    ];
    let expected = [
        region(0, 0x9_f000, Kind::Ram),
        region(0x9_f000, 0x10_0000, Kind::Reserved),
        region(MIB, 3 * MIB, Kind::Ram),
        region(3 * MIB, 5 * MIB, Kind::Reserved),
        region(6 * MIB, 7 * MIB, Kind::Reserved),
        region(7 * MIB, 8 * MIB, Kind::Acpi),
    ];
    assert_eq!(build(&regions), expected);
}

#[test]
fn keeps_an_empty_map_empty() {
    assert_eq!(build(&[]), []);
}

#[test]
fn keeps_every_entry_of_a_fragmented_map() {
    let kinds = [
        Kind::Ram,
        Kind::Reserved,
        Kind::Nvs,
        Kind::Unusable,
        Kind::Pmem,
    ];
    let regions: Vec<Region> = (0..300)
        .map(|i| region(i * MIB, (i + 1) * MIB, kinds[i as usize % kinds.len()]))
        .collect();
    assert_eq!(build(&regions), regions);
}

#[test]
fn numbers_the_kinds_as_the_kernel_does() {
    let codes = [
        (Kind::Ram, 1),
        (Kind::Reserved, 2),
        (Kind::Acpi, 3),
        (Kind::Nvs, 4),
        (Kind::Unusable, 5),
        (Kind::Pmem, 7),
        (Kind::SoftReserved, 0xefff_ffff),
    ];
    for (kind, code) in codes {
        assert_eq!(kind.code(), code);
    }
}

#[test]
fn writes_a_small_map_into_the_boot_parameters() {
    let map = alternating(5);
    let mut bp = vec![0xee; 4096];
    assert_eq!(write_zeropage(&mut bp, &map), 5);
    assert_eq!(bp[ZEROPAGE_COUNT], 5);
    for (j, r) in map.iter().enumerate() {
        assert_eq!(entry(&bp, ZEROPAGE_TABLE + j * ENTRY_SIZE), expected(r));
    }
    assert_eq!(bp[ZEROPAGE_COUNT - 1], 0xee);
    assert_eq!(bp[ZEROPAGE_COUNT + 1], 0xee);
    assert_eq!(bp[ZEROPAGE_TABLE - 1], 0xee);
    assert_eq!(bp[ZEROPAGE_TABLE + 5 * ENTRY_SIZE], 0xee);
}

#[test]
fn puts_the_entries_past_128_into_a_setup_data_node() {
    let map = alternating(300);
    let mut bp = vec![0; 4096];
    assert_eq!(write_zeropage(&mut bp, &map), 128);
    assert_eq!(bp[ZEROPAGE_COUNT], 128);
    let mut node = vec![0xee; 16 + 172 * ENTRY_SIZE + 1];
    write_ext(&mut node, 0, &map);
    assert_eq!(read_u64(&node, 0), 0);
    assert_eq!(read_u32(&node, 8), SETUP_E820_EXT);
    assert_eq!(read_u32(&node, 12), (172 * ENTRY_SIZE) as u32);
    for (j, r) in map.iter().enumerate() {
        let at = match j {
            0..128 => ZEROPAGE_TABLE + j * ENTRY_SIZE,
            _ => 16 + (j - 128) * ENTRY_SIZE,
        };
        let b = if j < 128 { &bp } else { &node };
        assert_eq!(entry(b, at), expected(r));
    }
    assert_eq!(node[16 + 172 * ENTRY_SIZE], 0xee);
}
