// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::vec::Vec;

use super::{omit, overlay, overlay_all};
use crate::linux::e820::{self, Kind, Region};

fn region(start: u64, end: u64, kind: Kind) -> Region {
    Region { start, end, kind }
}

/// `overlay`'s map, in a new vector.
fn overlaid(map: &[Region], r: Region) -> Vec<Region> {
    let mut out = Vec::new();
    overlay(map, r, &mut out);
    out
}

/// `omit`'s map, in a new vector.
fn omitted(map: &[Region], start: u64, end: u64) -> Vec<Region> {
    let mut out = Vec::new();
    omit(map, start, end, &mut out);
    out
}

/// `overlay_all`'s map, in a new vector.
fn overlaid_all(map: &[Region], rs: &[Region]) -> Vec<Region> {
    let (mut out, mut scratch) = (Vec::new(), Vec::new());
    overlay_all(map, rs, &mut out, &mut scratch);
    out
}

#[test]
fn cuts_a_range_out_of_one_region() {
    let map = [
        region(0, 0x9_f000, Kind::Ram),
        region(0x10_0000, 0x8000_0000, Kind::Ram),
    ];
    let hole = region(0x20_0000, 0x20_4000, Kind::Reserved);
    assert_eq!(
        overlaid(&map, hole),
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
        overlaid(&map, range),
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
    assert_eq!(overlaid(&map, below), [below, map[0]]);
    assert_eq!(
        overlaid(&map, start),
        [start, region(0x2000, 0x3000, Kind::Ram)]
    );
    assert_eq!(
        overlaid(&map, end),
        [region(0x1000, 0x2000, Kind::Ram), end]
    );
    assert_eq!(overlaid(&[], end), [end]);
}

#[test]
fn leaves_touching_pieces_for_build_to_merge() {
    let out = overlaid(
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
        e820::build(&overlaid_all(&map, &[rmrr, view, tables])),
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
    assert_eq!(overlaid_all(&map, &[]), map);
}

#[test]
fn lets_the_later_of_two_overlapping_ranges_win() {
    let map = [region(0, 0x4000, Kind::Ram)];
    let first = region(0x1000, 0x3000, Kind::Acpi);
    let second = region(0x2000, 0x4000, Kind::Reserved);
    assert_eq!(
        overlaid_all(&map, &[first, second]),
        [
            region(0, 0x1000, Kind::Ram),
            region(0x1000, 0x2000, Kind::Acpi),
            second,
        ]
    );
}

#[test]
fn reuses_the_storage_that_it_is_given() {
    let map = [region(0, 0x10_0000, Kind::Ram)];
    let rs: Vec<Region> = (1..=8)
        .map(|i| region(i * 0x1000, i * 0x1000 + 0x800, Kind::Reserved))
        .collect();
    let room = map.len() + 2 * rs.len();
    let (mut out, mut scratch) = (Vec::with_capacity(room), Vec::with_capacity(room));
    let buffers = [out.as_ptr(), scratch.as_ptr()];
    overlay_all(&map, &rs, &mut out, &mut scratch);
    // Each range splits the RAM after the last one, so the map reaches its bound, in the storage
    // that it was given.
    assert_eq!(out.len(), room);
    assert!(buffers.contains(&out.as_ptr()) && buffers.contains(&scratch.as_ptr()));
    assert_ne!(out.as_ptr(), scratch.as_ptr());
    // A step clears what its storage held.
    overlay(&map, rs[0], &mut out);
    assert_eq!(
        out,
        [
            region(0, 0x1000, Kind::Ram),
            rs[0],
            region(0x1800, 0x10_0000, Kind::Ram),
        ]
    );
}

#[test]
fn omits_a_window_inside_hvs_reserved_memory() {
    // The root's map reserves hv's boot pool; hv-ctl's register window lies inside it.
    let map = [
        region(0, 0x9_f000, Kind::Ram),
        region(0x10_0000, 0x7000_0000, Kind::Ram),
        region(0x7000_0000, 0x7100_0000, Kind::Reserved),
        region(0x7100_0000, 0x8000_0000, Kind::Ram),
    ];
    let out = omitted(&map, 0x7080_0000, 0x7080_2000);
    assert_eq!(
        out,
        [
            map[0],
            map[1],
            region(0x7000_0000, 0x7080_0000, Kind::Reserved),
            region(0x7080_2000, 0x7100_0000, Kind::Reserved),
            map[3],
        ]
    );
    // The only split, one more region; and the pieces stay apart once built.
    assert_eq!(out.len(), map.len() + 1);
    assert_eq!(e820::build(&out), out);
}

#[test]
fn omits_parts_of_several_regions_of_different_kinds() {
    let map = [
        region(0, 0x1000, Kind::Ram),
        region(0x2000, 0x3000, Kind::Acpi),
        region(0x3000, 0x3800, Kind::Nvs),
        region(0x4000, 0x5000, Kind::Reserved),
    ];
    assert_eq!(
        omitted(&map, 0x800, 0x4800),
        [
            region(0, 0x800, Kind::Ram),
            region(0x4800, 0x5000, Kind::Reserved),
        ]
    );
}

#[test]
fn drops_the_regions_that_the_hole_covers_whole() {
    let map = [
        region(0, 0x1000, Kind::Ram),
        region(0x1000, 0x2000, Kind::Reserved),
        region(0x2000, 0x3000, Kind::Ram),
    ];
    assert_eq!(omitted(&map, 0x1000, 0x2000), [map[0], map[2]]);
    assert_eq!(omitted(&map, 0, 0x3000), []);
}

#[test]
fn splits_nothing_at_a_regions_edges() {
    let map = [region(0x1000, 0x3000, Kind::Ram)];
    assert_eq!(
        omitted(&map, 0x1000, 0x2000),
        [region(0x2000, 0x3000, Kind::Ram)]
    );
    assert_eq!(
        omitted(&map, 0x2000, 0x3000),
        [region(0x1000, 0x2000, Kind::Ram)]
    );
    // Holes in the gaps around it leave it whole, and an empty map stays empty.
    assert_eq!(omitted(&map, 0, 0x1000), map);
    assert_eq!(omitted(&map, 0x3000, 0x4000), map);
    assert_eq!(omitted(&[], 0x1000, 0x2000), []);
}

#[test]
fn clears_the_storage_that_it_writes() {
    // hv's loader omits the window into the overlays' scratch storage, which holds a whole map.
    let map = [region(0, 0x4000, Kind::Reserved)];
    let mut out = Vec::from([region(0x8000, 0x9000, Kind::Ram)]);
    omit(&map, 0x1000, 0x3000, &mut out);
    assert_eq!(
        out,
        [
            region(0, 0x1000, Kind::Reserved),
            region(0x3000, 0x4000, Kind::Reserved),
        ]
    );
}
