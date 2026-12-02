// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::vec::Vec;

use super::{from_regions, kind};
use crate::info::MAX_FRAMES;
use crate::linux::e820::{self, Kind, Region};
use crate::map::{FirmwareKind, Kind as MapKind};
use crate::regions;

fn frames(start: u64, pages: u64, kind: MapKind) -> regions::Region {
    regions::Region { start, pages, kind }
}

fn region(start: u64, end: u64, kind: Kind) -> Region {
    Region { start, end, kind }
}

#[test]
fn maps_each_kind_as_the_efi_stub_does() {
    let kinds = [
        (MapKind::Ram, Kind::Ram),
        (MapKind::Hv, Kind::Reserved),
        (MapKind::Firmware(FirmwareKind::Reserved), Kind::Reserved),
        (MapKind::Firmware(FirmwareKind::AcpiReclaim), Kind::Acpi),
        (MapKind::Firmware(FirmwareKind::AcpiNvs), Kind::Nvs),
        (MapKind::Firmware(FirmwareKind::Unusable), Kind::Unusable),
        (MapKind::Firmware(FirmwareKind::Persistent), Kind::Pmem),
        (
            MapKind::Firmware(FirmwareKind::SoftReserved),
            Kind::SoftReserved,
        ),
    ];
    for (from, to) in kinds {
        assert_eq!(kind(from), to, "{from:?}");
    }
}

#[test]
fn turns_frames_into_bytes() {
    let rs = [
        frames(0, 0x9f, MapKind::Ram),
        frames(0x100, 0x7_ef00, MapKind::Ram),
        frames(0x7_f000, 0x80, MapKind::Firmware(FirmwareKind::AcpiReclaim)),
        frames(0x7_f080, 0x10, MapKind::Firmware(FirmwareKind::AcpiNvs)),
        frames(
            0xe_0000,
            0x1_0000,
            MapKind::Firmware(FirmwareKind::Reserved),
        ),
        frames(0x10_0000, 0x10_0000, MapKind::Ram),
    ];
    assert_eq!(
        from_regions(&rs),
        [
            region(0, 0x9_f000, Kind::Ram),
            region(0x10_0000, 0x7f00_0000, Kind::Ram),
            region(0x7f00_0000, 0x7f08_0000, Kind::Acpi),
            region(0x7f08_0000, 0x7f09_0000, Kind::Nvs),
            region(0xe000_0000, 0xf000_0000, Kind::Reserved),
            region(0x1_0000_0000, 0x2_0000_0000, Kind::Ram),
        ]
    );
    assert_eq!(from_regions(&[]), Vec::new());
}

#[test]
fn reaches_the_top_of_a_52_bit_address_space() {
    let top = frames(MAX_FRAMES - 1, 1, MapKind::Ram);
    assert_eq!(
        from_regions(&[top]),
        [region(0xf_ffff_ffff_f000, 1 << 52, Kind::Ram)]
    );
}

#[test]
fn leaves_touching_regions_for_build_to_merge() {
    let rs = [
        frames(0x100, 0x100, MapKind::Ram),
        frames(0x200, 0x100, MapKind::Ram),
        frames(0x300, 0x10, MapKind::Hv),
        frames(0x310, 0x10, MapKind::Firmware(FirmwareKind::Reserved)),
    ];
    assert_eq!(
        e820::build(&from_regions(&rs)),
        [
            region(0x10_0000, 0x30_0000, Kind::Ram),
            region(0x30_0000, 0x32_0000, Kind::Reserved),
        ]
    );
}
