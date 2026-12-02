// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{overlay, overlay_all};
use crate::linux::e820::{self, Kind, Region};

fn region(start: u64, end: u64, kind: Kind) -> Region {
    Region { start, end, kind }
}

#[test]
fn cuts_a_range_out_of_one_region() {
    let map = [
        region(0, 0x9_f000, Kind::Ram),
        region(0x10_0000, 0x8000_0000, Kind::Ram),
    ];
    let hole = region(0x20_0000, 0x20_4000, Kind::Reserved);
    assert_eq!(
        overlay(&map, hole),
        [
            region(0, 0x9_f000, Kind::Ram),
            region(0x10_0000, 0x20_0000, Kind::Ram),
            hole,
            region(0x20_4000, 0x8000_0000, Kind::Ram),
        ]
    );
}

#[test]
fn covers_parts_of_several_regions_and_a_gap() {
    let map = [
        region(0, 0x1000, Kind::Ram),
        region(0x2000, 0x3000, Kind::Acpi),
        region(0x4000, 0x5000, Kind::Ram),
    ];
    let range = region(0x800, 0x4800, Kind::Reserved);
    assert_eq!(
        overlay(&map, range),
        [
            region(0, 0x800, Kind::Ram),
            range,
            region(0x4800, 0x5000, Kind::Ram),
        ]
    );
}

#[test]
fn keeps_what_lies_outside_at_the_edges() {
    let map = [region(0x1000, 0x3000, Kind::Ram)];
    let below = region(0, 0x1000, Kind::Unusable);
    let start = region(0x1000, 0x2000, Kind::Acpi);
    let end = region(0x2000, 0x3000, Kind::Nvs);
    assert_eq!(overlay(&map, below), [below, map[0]]);
    assert_eq!(
        overlay(&map, start),
        [start, region(0x2000, 0x3000, Kind::Ram)]
    );
    assert_eq!(overlay(&map, end), [region(0x1000, 0x2000, Kind::Ram), end]);
    assert_eq!(overlay(&[], end), [end]);
}

#[test]
fn leaves_touching_pieces_for_build_to_merge() {
    let out = overlay(
        &[region(0, 0x4000, Kind::Ram)],
        region(0x1000, 0x2000, Kind::Ram),
    );
    assert_eq!(out.len(), 3);
    assert_eq!(e820::build(&out), [region(0, 0x4000, Kind::Ram)]);
}

#[test]
fn reserves_each_range_in_turn() {
    let map = [
        region(0, 0x9_f000, Kind::Ram),
        region(0x10_0000, 0x8000_0000, Kind::Ram),
        region(0xfee0_0000, 0xfee0_1000, Kind::Reserved),
    ];
    let rmrr = region(0x7c00_0000, 0x8000_0000, Kind::Reserved);
    let view = region(0x7b00_0000, 0x7b00_2000, Kind::Acpi);
    let tables = region(0x7b00_2000, 0x7b00_3000, Kind::Reserved);
    assert_eq!(
        e820::build(&overlay_all(&map, &[rmrr, view, tables])),
        [
            region(0, 0x9_f000, Kind::Ram),
            region(0x10_0000, 0x7b00_0000, Kind::Ram),
            view,
            tables,
            region(0x7b00_3000, 0x7c00_0000, Kind::Ram),
            rmrr,
            map[2],
        ]
    );
    assert_eq!(overlay_all(&map, &[]), map);
}

#[test]
fn lets_the_later_of_two_overlapping_ranges_win() {
    let map = [region(0, 0x4000, Kind::Ram)];
    let first = region(0x1000, 0x3000, Kind::Acpi);
    let second = region(0x2000, 0x4000, Kind::Reserved);
    assert_eq!(
        overlay_all(&map, &[first, second]),
        [
            region(0, 0x1000, Kind::Ram),
            region(0x1000, 0x2000, Kind::Acpi),
            second,
        ]
    );
}
