// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

const LIMIT: u64 = 1 << 24;

fn region(start: u64, pages: u64, kind: RegionKind) -> Region {
    Region { start, pages, kind }
}

/// A memory map with low RAM, hv's memory, a firmware range, and RAM up to 2 GiB.
fn table() -> FrameTable {
    let regions = [
        region(0, 0xa0, RegionKind::Ram),
        region(0x100, 0x100, RegionKind::Hv),
        region(0x200, 0x10, RegionKind::Reserved),
        region(0x210, 0x7_fdf0, RegionKind::Ram),
    ];
    FrameTable::new(&regions, LIMIT)
}

#[test]
fn new_gives_each_frame_its_region_kind() {
    let table = table();
    assert_eq!(table.frames(), LIMIT);
    assert_eq!(table.owner(0x9f), Owner::Root);
    assert_eq!(table.owner(0xa0), Owner::Reserved);
    assert_eq!(table.owner(0x1ff), Owner::Hv);
    assert_eq!(table.owner(0x200), Owner::Reserved);
    assert_eq!(table.owner(0x7_ffff), Owner::Root);
    assert_eq!(table.owner(0x8_0000), Owner::Reserved);
    assert_eq!(table.owner(LIMIT - 1), Owner::Reserved);
    let high = FrameTable::new(&[region(LOW_FRAMES, 0x10, RegionKind::Ram)], LIMIT);
    assert_eq!(high.owner(LOW_FRAMES + 0xf), Owner::Root);
    assert_eq!(high.owner(LOW_FRAMES + 0x10), Owner::Reserved);
}

#[test]
fn reserve_takes_ram_and_firmware_frames_but_not_hv_frames() {
    let mut table = table();
    assert_eq!(table.reserve(0x9f, 2), Ok(()));
    assert_eq!(table.reserve(LIMIT - 1, 1), Ok(()));
    assert_eq!(table.owner(0x9e), Owner::Root);
    assert_eq!(table.owner(0x9f), Owner::Reserved);
    assert_eq!(table.reserve(0x1ff, 2), Err(Error::Invalid));
    assert_eq!(table.reserve(LIMIT - 1, 2), Err(Error::Invalid));
    assert_eq!(table.owner(0x1ff), Owner::Hv);
}

#[test]
fn claim_takes_mmio_but_not_ram() {
    let mut table = table();
    assert_eq!(table.claim(0xf_ed90, 2), Ok(()));
    assert_eq!(table.owner(0xf_ed8f), Owner::Reserved);
    assert_eq!(table.owner(0xf_ed91), Owner::Hv);
    assert_eq!(table.owner(0xf_ed92), Owner::Reserved);
    assert_eq!(table.claim(0x7_ffff, 2), Err(Error::Invalid));
    assert_eq!(table.claim(LOW_FRAMES, 1), Err(Error::Invalid));
    assert_eq!(table.owner(0x8_0000), Owner::Reserved);
}
