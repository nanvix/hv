// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_boot::info::Frames;
use hv_boot::map::FirmwareKind;

use super::*;
use crate::table::Owner;

/// CPUID 80000008H:EAX on a processor with 39-bit physical and 48-bit linear addresses.
const ADDRESS_SIZES: u32 = 0x3027;

fn region(start: u64, pages: u64, kind: Kind) -> hv_boot::regions::Region {
    hv_boot::regions::Region { start, pages, kind }
}

/// A memory map with low RAM, ACPI tables, and RAM from 1 MiB to 2 GiB.
fn regions() -> [hv_boot::regions::Region; 3] {
    [
        region(0, 0xa0, Kind::Ram),
        region(0xe0, 0x20, Kind::Firmware(FirmwareKind::AcpiReclaim)),
        region(0x100, 0x7_ff00, Kind::Ram),
    ]
}

fn frames(start: u64, end: u64) -> Frames {
    Frames { start, end }
}

/// hv's memory in RAM, without a persistent log region, and the root's payloads after it.
fn layout() -> Layout {
    Layout {
        image: frames(0x1000, 0x1200),
        pool: frames(0x2000, 0x3000),
        trampoline: frames(0x10, 0x11),
        persistent_log: frames(0, 0),
        page_tables: frames(0x1200, 0x1210),
        stack: frames(0x1210, 0x1220),
        boot_info: frames(0x1220, 0x1221),
        memory_map: frames(0x1221, 0x1222),
        kernel: frames(0x4000, 0x5000),
        initrd: frames(0x5000, 0x6000),
        cmdline: frames(0x6000, 0x6001),
    }
}

fn boot(layout: &Layout, rmrrs: &[Reserved], units: &[Unit]) -> Result<FrameTable, Refusal> {
    FrameTable::from_platform(&regions(), layout, ADDRESS_SIZES, rmrrs, units, None)
}

#[test]
fn the_frame_limit_follows_the_physical_address_width() {
    assert_eq!(frame_limit(ADDRESS_SIZES), 1 << 27);
    assert_eq!(frame_limit(0x3034), 1 << 40);
    assert_eq!(frame_limit(0x3040), 1 << 40);
    assert_eq!(frame_limit(0x3020), 1 << 20);
    assert_eq!(frame_limit(0x3000), 1 << 20);
}

#[test]
fn hvs_ranges_and_the_units_registers_are_hvs_and_the_rmrrs_reserved() {
    let rmrrs = [Reserved {
        base: 0x7_0000,
        last: 0x7_1fff,
    }];
    let units = [Unit {
        base: 0xfed9_0000,
        size: 0,
    }];
    let given = layout();
    let table = boot(&given, &rmrrs, &units).unwrap();
    assert_eq!(table.frames(), 1 << 27);
    let hv = [
        given.image,
        given.pool,
        given.trampoline,
        given.page_tables,
        given.stack,
        given.boot_info,
        given.memory_map,
        frames(0xfed90, 0xfed91),
    ];
    // The root's payloads, and the RAM around hv's ranges and the RMRR.
    let root = [
        given.kernel,
        given.initrd,
        given.cmdline,
        frames(0, 0x10),
        frames(0x11, 0x70),
        frames(0x72, 0xa0),
        frames(0x1222, 0x2000),
        frames(0x3000, 0x4000),
        frames(0x7_ffff, 0x8_0000),
    ];
    let reserved = [
        frames(0x70, 0x72),
        frames(0xa0, 0x100),
        frames(0x8_0000, 0x8_0001),
        frames(0xfed91, 0xfed92),
        frames((1 << 27) - 1, 1 << 27),
    ];
    for (ranges, owner) in [
        (&hv[..], Owner::Hv),
        (&root[..], Owner::Root),
        (&reserved[..], Owner::Reserved),
    ] {
        for range in ranges {
            for frame in [range.start, range.end - 1] {
                assert_eq!(table.owner(frame), owner, "{frame:#x}");
            }
        }
    }
}

#[test]
fn an_empty_range_keeps_nothing_wherever_it_starts() {
    // Above the table's span, where hv couldn't carve even an empty range, and inside RAM.
    for (start, owner) in [(1 << 26, Owner::Reserved), (0x3000, Owner::Root)] {
        let mut no_log = layout();
        no_log.persistent_log = frames(start, start);
        let table = boot(&no_log, &[], &[]).unwrap();
        assert_eq!(table.owner(start), owner);
    }
}

#[test]
fn hv_refuses_a_platform_that_breaks_the_tables_rules() {
    let mut stack_outside_ram = layout();
    stack_outside_ram.stack = frames(0xa0, 0xa1);
    assert_eq!(
        boot(&stack_outside_ram, &[], &[]).err(),
        Some(Refusal::Hv(Range {
            start: 0xa0,
            pages: 1
        }))
    );
    let unit = Unit {
        base: 0xfed9_0000,
        size: 0,
    };
    let rmrr = Reserved {
        base: 0xfed9_0000,
        last: 0xfed9_0fff,
    };
    assert_eq!(
        boot(&layout(), &[rmrr], &[unit]).err(),
        Some(Refusal::ReservedUnit { memory: rmrr, unit })
    );
    let unsorted = [region(0x100, 0x10, Kind::Ram), region(0, 0x10, Kind::Ram)];
    assert_eq!(
        FrameTable::from_platform(&unsorted, &layout(), ADDRESS_SIZES, &[], &[], None).err(),
        Some(Refusal::Map)
    );
}

#[test]
fn a_table_needs_no_range_past_its_end_but_memory() {
    let limit = frame_limit(ADDRESS_SIZES);
    let needs = |more: &[(u64, u64, Kind)]| {
        let mut map = regions().to_vec();
        map.extend(
            more.iter()
                .map(|&(start, pages, kind)| region(start, pages, kind)),
        );
        let n = needed(&map, limit);
        let table = FrameTable::from_platform(&map[..n], &layout(), ADDRESS_SIZES, &[], &[], None);
        (n, table.err())
    };
    let reserved = Kind::Firmware(FirmwareKind::Reserved);
    let mmio = Kind::Firmware(FirmwareKind::Mmio);
    assert_eq!(
        needs(&[(limit, 1, reserved), (limit + 1, 8, mmio)]),
        (3, None)
    );
    // A range that ends where the table does is the table's, and one that crosses its end isn't.
    assert_eq!(
        needs(&[(limit - 1, 1, reserved), (limit, 1, mmio)]),
        (4, None)
    );
    assert_eq!(
        needs(&[(limit - 1, 2, mmio), (limit + 1, 1, reserved)]),
        (3, None)
    );
    // hv refuses memory past the end, wherever it lies among the ranges there.
    for kind in [Kind::Ram, Kind::Firmware(FirmwareKind::Persistent)] {
        let map = [
            (limit, 1, reserved),
            (limit + 1, 1, kind),
            (limit + 2, 1, mmio),
        ];
        assert_eq!(needs(&map), (5, Some(Refusal::Map)), "{kind:?}");
        assert_eq!(
            needs(&[(limit - 1, 2, kind)]),
            (4, Some(Refusal::Map)),
            "{kind:?}"
        );
    }
}

#[test]
fn the_frame_of_all_ones_is_a_reserved_frame_of_the_boot_pool() {
    let boot = |units: &[Unit], ones| {
        FrameTable::from_platform(&regions(), &layout(), ADDRESS_SIZES, &[], units, Some(ones))
    };
    let table = boot(&[], 0x2fff).unwrap();
    assert_eq!(table.owner(0x2fff), Owner::Reserved);
    assert_eq!(table.owner(0x2ffe), Owner::Hv);
    // Outside the pool, even in hv's image.
    for ones in [0x3000, 0x1000, 0x7_0000] {
        assert_eq!(boot(&[], ones).err(), Some(Refusal::Ones(ones)));
    }
    // In the pool, but under a unit's registers, which the table refuses first: MMIO over hv's
    // memory would shadow it once it decodes, whether it holds `ones` or not.
    let unit = Unit {
        base: 0x200_0000,
        size: 0,
    };
    let kept = Range {
        start: 0x2000,
        pages: 1,
    };
    for ones in [0x2000, 0x2fff] {
        assert_eq!(boot(&[unit], ones).err(), Some(Refusal::KeptRam(kept)));
    }
}
