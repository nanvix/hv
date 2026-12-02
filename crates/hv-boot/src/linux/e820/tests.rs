// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::vec::Vec;

use super::{Kind, Region, build};

const MIB: u64 = 1 << 20;

fn region(start: u64, end: u64, kind: Kind) -> Region {
    Region { start, end, kind }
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
