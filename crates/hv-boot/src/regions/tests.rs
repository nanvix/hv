// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Region, sort};
use crate::map::{FirmwareKind, Kind};
use crate::testing::{DESCRIPTOR_SIZE, memory_map};

const EMPTY: Region = Region {
    start: 0,
    pages: 0,
    kind: Kind::Ram,
};

#[test]
fn sorts_the_descriptors_as_ovmf_lists_them_with_4_gib() {
    let map = memory_map(&[
        (7, 0, 0x9f),
        (7, 0x10_0000, 0x7_fe00),
        (7, 0x1_0000_0000, 0x8_0000),
        (0, 0xe000_0000, 0x1_0000),
        (11, 0xffc0_0000, 0x400),
    ]);
    let mut out = [EMPTY; 8];
    assert_eq!(sort(&map, DESCRIPTOR_SIZE, 5, &mut out), Some(5));
    let reserved = Kind::Firmware(FirmwareKind::Reserved);
    let mmio = Kind::Firmware(FirmwareKind::Mmio);
    let expected = [
        Region {
            start: 0,
            pages: 0x9f,
            kind: Kind::Ram,
        },
        Region {
            start: 0x100,
            pages: 0x7_fe00,
            kind: Kind::Ram,
        },
        Region {
            start: 0xe_0000,
            pages: 0x1_0000,
            kind: reserved,
        },
        Region {
            start: 0xf_fc00,
            pages: 0x400,
            kind: mmio,
        },
        Region {
            start: 0x10_0000,
            pages: 0x8_0000,
            kind: Kind::Ram,
        },
    ];
    assert_eq!(out[..5], expected);
    assert_eq!(out[5], EMPTY);
}

#[test]
fn needs_room_for_every_descriptor() {
    let map = memory_map(&[(7, 0x5000, 1), (7, 0, 1)]);
    let mut out = [EMPTY; 1];
    assert_eq!(sort(&map, DESCRIPTOR_SIZE, 2, &mut out), None);
    assert_eq!(sort(&memory_map(&[]), DESCRIPTOR_SIZE, 0, &mut []), Some(0));
}
