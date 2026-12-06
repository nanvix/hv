// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use alloc::string::ToString;

use super::*;

const LIMIT: u64 = 1 << 24;

/// The registers of QEMU's IOMMU, below 4 GiB.
const IOMMU: Range = Range {
    start: 0xf_ed90,
    pages: 1,
};

fn region(start: u64, pages: u64, kind: RegionKind) -> Region {
    Region { start, pages, kind }
}

/// A memory map with low RAM, hv's memory, a firmware range, and RAM up to 2 GiB.
fn regions() -> [Region; 4] {
    [
        region(0, 0xa0, RegionKind::Ram),
        region(0x100, 0x100, RegionKind::Hv),
        region(0x200, 0x10, RegionKind::Reserved),
        region(0x210, 0x7_fdf0, RegionKind::Ram),
    ]
}

fn table() -> FrameTable {
    FrameTable::new(&regions(), LIMIT)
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
fn reserved_regions_take_no_codes() {
    // A reserved range just below the limit, like the HyperTransport hole that QEMU reserves for
    // AMD CPU models.
    let mut regions = regions().to_vec();
    regions.push(region(LIMIT - 0x30_0000, 0x30_0000, RegionKind::Reserved));
    let table = FrameTable::new(&regions, LIMIT);
    assert_eq!(table.owner(0x7_ffff), Owner::Root);
    assert_eq!(table.owner(LIMIT - 0x30_0001), Owner::Reserved);
    assert_eq!(table.owner(LIMIT - 1), Owner::Reserved);
    // The codes still end at 4 GiB, so MMIO above it can't be kept.
    let high = Range {
        start: LOW_FRAMES,
        pages: 1,
    };
    assert_eq!(
        FrameTable::boot(&regions, LIMIT, &[], &[], &[high]).err(),
        Some(Refusal::KeptAboveSpan {
            range: high,
            span: LOW_FRAMES
        })
    );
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

#[test]
fn carve_takes_root_ram_only() {
    let mut table = table();
    assert_eq!(table.carve(0x9e, 2), Ok(()));
    assert_eq!(table.owner(0x9d), Owner::Root);
    assert_eq!(table.owner(0x9f), Owner::Hv);
    assert_eq!(table.carve(0x9f, 1), Err(Error::Invalid));
    assert_eq!(table.carve(0x20f, 2), Err(Error::Invalid));
    assert_eq!(table.carve(LOW_FRAMES, 1), Err(Error::Invalid));
    assert_eq!(table.owner(0x210), Owner::Root);
}

#[test]
fn lend_reserves_one_of_hvs_frames_only() {
    let mut table = table();
    let lent = (table.hv_count() - 1, table.root_count());
    assert_eq!(table.lend(0x1ff), Ok(()));
    assert_eq!(table.owner(0x1fe), Owner::Hv);
    assert_eq!(table.owner(0x1ff), Owner::Reserved);
    assert_eq!((table.hv_count(), table.root_count()), lent);
    // A frame that isn't hv's any more, the root's RAM, and a frame past the codes, which end at
    // 4 GiB: each fails, and changes nothing.
    for frame in [0x1ff, 0x9f, LOW_FRAMES] {
        assert_eq!(table.lend(frame), Err(Error::Invalid));
    }
    assert_eq!(table.owner(0x1ff), Owner::Reserved);
    assert_eq!(table.owner(0x9f), Owner::Root);
    assert_eq!(table.owner(LOW_FRAMES), Owner::Reserved);
    assert_eq!((table.hv_count(), table.root_count()), lent);
}

#[test]
fn boot_keeps_hv_memory_and_mmio_and_reserves_firmware_ranges() {
    // hv's memory is RAM in the memory map, as hvloader's allocations are.
    let hv = [Range {
        start: 0x1000,
        pages: 0x10,
    }];
    let firmware = [Range {
        start: 0x9f,
        pages: 2,
    }];
    let table = FrameTable::boot(&regions(), LIMIT, &hv, &firmware, &[IOMMU]).unwrap();
    assert_eq!(table.owner(0x9e), Owner::Root);
    assert_eq!(table.owner(0x9f), Owner::Reserved);
    assert_eq!(table.owner(0x1ff), Owner::Hv);
    assert_eq!(table.owner(0xfff), Owner::Root);
    assert_eq!(table.owner(0x100f), Owner::Hv);
    assert_eq!(table.owner(0x1010), Owner::Root);
    assert_eq!(table.owner(IOMMU.start), Owner::Hv);
    assert_eq!(table.owner(IOMMU.start + 1), Owner::Reserved);
}

#[test]
fn boot_refuses_to_start_when_kept_mmio_lies_above_the_span() {
    // The memory map ends at 2 GiB, so the table's codes end at 4 GiB.
    let high = Range {
        start: LOW_FRAMES + 0x10,
        pages: 1,
    };
    let refusal = FrameTable::boot(&regions(), LIMIT, &[], &[], &[IOMMU, high]).err();
    assert_eq!(
        refusal,
        Some(Refusal::KeptAboveSpan {
            range: high,
            span: LOW_FRAMES
        })
    );
    assert_eq!(
        refusal.unwrap().to_string(),
        "MMIO 0x100010000..0x100011000 that hv keeps from the root lies above the frame \
         table's span, which ends at 0x100000000"
    );
    // A memory map that ends above the registers gives the table codes for them.
    let mut regions = regions().to_vec();
    regions.push(region(LOW_FRAMES + 0x100, 0x100, RegionKind::Ram));
    let table = FrameTable::boot(&regions, LIMIT, &[], &[], &[IOMMU, high]).unwrap();
    assert_eq!(table.owner(high.start), Owner::Hv);
}

#[test]
fn boot_refuses_to_start_on_maps_and_ranges_that_the_table_cant_hold() {
    let mut unsorted = regions();
    unsorted.swap(0, 1);
    assert_eq!(
        FrameTable::boot(&unsorted, LIMIT, &[], &[], &[]).err(),
        Some(Refusal::Map)
    );
    assert_eq!(
        FrameTable::boot(&regions(), LOW_FRAMES - 1, &[], &[], &[]).err(),
        Some(Refusal::Map)
    );
    // hv's memory must be the root's RAM: not firmware memory, and not taken twice.
    let low = Range {
        start: 0x9f,
        pages: 2,
    };
    assert_eq!(
        FrameTable::boot(&regions(), LIMIT, &[low], &[], &[]).err(),
        Some(Refusal::Hv(low))
    );
    let hv = Range {
        start: 0x1000,
        pages: 0x10,
    };
    assert_eq!(
        FrameTable::boot(&regions(), LIMIT, &[hv, hv], &[], &[]).err(),
        Some(Refusal::Hv(hv))
    );
    // Firmware ranges can't reach hv's memory, from the memory map or carved.
    let image = Range {
        start: 0x1ff,
        pages: 2,
    };
    assert_eq!(
        FrameTable::boot(&regions(), LIMIT, &[], &[image], &[]).err(),
        Some(Refusal::Firmware(image))
    );
    assert_eq!(
        FrameTable::boot(&regions(), LIMIT, &[hv], &[hv], &[]).err(),
        Some(Refusal::Firmware(hv))
    );
    let ram = Range {
        start: 0x7_ffff,
        pages: 2,
    };
    assert_eq!(
        FrameTable::boot(&regions(), LIMIT, &[], &[], &[IOMMU, ram]).err(),
        Some(Refusal::KeptRam(ram))
    );
    // Nor can kept MMIO lie over hv's memory, from the memory map or carved: once it decodes, hv's
    // memory there would be gone.
    for kept in [hv, image] {
        assert_eq!(
            FrameTable::boot(&regions(), LIMIT, &[hv], &[], &[IOMMU, kept]).err(),
            Some(Refusal::KeptRam(kept))
        );
    }
    // A range listed twice claims its frames twice, as an IOMMU that two IVHD types describe might.
    let table = FrameTable::boot(&regions(), LIMIT, &[hv], &[], &[IOMMU, IOMMU]).unwrap();
    assert_eq!(table.owner(IOMMU.start), Owner::Hv);
}
