// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::vec::Vec;

use super::{Descriptor, Error, FirmwareKind, Kind, MEMORY_SP, check, descriptor, kind};

/// OVMF's descriptor size: the 40-byte layout plus 8 bytes of padding.
const SIZE: u32 = 48;
const LIMIT: u64 = 1 << 40;

/// A memory map of `SIZE`-byte descriptors, each `(memory type, physical start, pages)`.
fn map(descriptors: &[(u32, u64, u64)]) -> Vec<u8> {
    let mut map = Vec::new();
    for &(memory_type, physical_start, pages) in descriptors {
        let mut bytes = [0xa5; SIZE as usize];
        bytes[0..4].copy_from_slice(&memory_type.to_le_bytes());
        bytes[8..16].copy_from_slice(&physical_start.to_le_bytes());
        bytes[16..24].copy_from_slice(&0u64.to_le_bytes());
        bytes[24..32].copy_from_slice(&pages.to_le_bytes());
        bytes[32..40].copy_from_slice(&0xfu64.to_le_bytes());
        map.extend_from_slice(&bytes);
    }
    map
}

#[test]
fn reads_the_descriptors_of_a_sorted_disjoint_map() {
    let map = map(&[
        (3, 0, 0x9f),
        (0, 0x9f000, 0x61),
        (7, 0x10_0000, 0x700),
        (9, 0x80_0000, 4),
    ]);
    assert_eq!(check(&map, SIZE, 1, LIMIT), Ok(4));
    let third = Descriptor {
        memory_type: 7,
        physical_start: 0x10_0000,
        pages: 0x700,
        attribute: 0xf,
    };
    assert_eq!(descriptor(&map, SIZE, 2), third);
    let kinds: Vec<_> = (0..4)
        .map(|i| {
            let d = descriptor(&map, SIZE, i);
            kind(d.memory_type, d.attribute)
        })
        .collect();
    let reserved = Kind::Firmware(FirmwareKind::Reserved);
    let acpi = Kind::Firmware(FirmwareKind::AcpiReclaim);
    assert_eq!(kinds, [Kind::Ram, reserved, Kind::Ram, acpi]);
}

#[test]
fn keeps_special_purpose_memory_out_of_ram() {
    let mut map = map(&[(7, 0, 1), (7, 0x1000, 1), (4, 0x2000, 1)]);
    let sp = (0xf | MEMORY_SP).to_le_bytes();
    map[SIZE as usize + 32..SIZE as usize + 40].copy_from_slice(&sp);
    map[2 * SIZE as usize + 32..2 * SIZE as usize + 40].copy_from_slice(&sp);
    let kinds: Vec<_> = (0..3)
        .map(|i| {
            let d = descriptor(&map, SIZE, i);
            kind(d.memory_type, d.attribute)
        })
        .collect();
    let soft = Kind::Firmware(FirmwareKind::SoftReserved);
    assert_eq!(kinds, [Kind::Ram, soft, Kind::Ram]);
    assert_eq!(kind(15, 0xf), Kind::Firmware(FirmwareKind::Reserved));
}

#[test]
fn rejects_unaligned_empty_and_oversized_descriptors() {
    let unaligned = map(&[(7, 0, 1), (7, 0x1800, 1)]);
    assert_eq!(check(&unaligned, SIZE, 1, LIMIT), Err(Error::Descriptor(1)));
    let empty = map(&[(7, 0, 0)]);
    assert_eq!(check(&empty, SIZE, 1, LIMIT), Err(Error::Descriptor(0)));
    let above = map(&[(7, 0, 1), (7, (LIMIT - 1) << 12, 2)]);
    assert_eq!(check(&above, SIZE, 1, LIMIT), Err(Error::Descriptor(1)));
    let wrapping = map(&[(7, 0x1000, u64::MAX)]);
    assert_eq!(check(&wrapping, SIZE, 1, LIMIT), Err(Error::Descriptor(0)));
}

#[test]
fn rejects_overlapping_descriptors_in_any_order() {
    let overlapping = map(&[(7, 0, 2), (7, 0x1000, 1)]);
    assert_eq!(
        check(&overlapping, SIZE, 1, LIMIT),
        Err(Error::Overlap(0, 1))
    );
    let later = map(&[(7, 0x5000, 1), (7, 0, 1), (7, 0x4000, 2)]);
    assert_eq!(check(&later, SIZE, 1, LIMIT), Err(Error::Overlap(0, 2)));
}

#[test]
fn accepts_disjoint_descriptors_out_of_order() {
    // The end of OVMF's map for q35 with 4 GiB of RAM: the RAM above 4 GiB, then the reserved
    // and MMIO ranges below it, which EDK2 appends to the map last.
    let ovmf = map(&[
        (7, 0, 0x7_ff00),
        (10, 0x7ff7_8000, 0x88),
        (7, 0x1_0000_0000, 0x8_0000),
        (0, 0xe000_0000, 0x1_0000),
        (11, 0xffc0_0000, 0x400),
    ]);
    assert_eq!(check(&ovmf, SIZE, 1, LIMIT), Ok(5));
}

#[test]
fn rejects_layouts_that_it_doesnt_read() {
    let one = map(&[(7, 0, 1)]);
    assert_eq!(check(&one, SIZE, 2, LIMIT), Err(Error::Format));
    assert_eq!(check(&one[..40], 40, 1, LIMIT), Ok(1));
    assert_eq!(check(&one[..32], 32, 1, LIMIT), Err(Error::Format));
    assert_eq!(check(&one[..44], 44, 1, LIMIT), Err(Error::Format));
    assert_eq!(check(&one[..47], SIZE, 1, LIMIT), Err(Error::Format));
    assert_eq!(check(&[], SIZE, 1, LIMIT), Ok(0));
}
