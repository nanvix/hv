// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Host tests over the UEFI memory maps of QEMU's q35 machine (`tests/fixtures/README.md`): the
//! frame table that hv builds from each map, its boot-time changes, and the pool at run time.

use std::alloc::{Layout, alloc_zeroed};

use hv_mm::frames::Frames;
use hv_mm::region::{self, Region, RegionKind};
use hv_mm::table::build::{LOW_FRAMES, Range, Refusal};
use hv_mm::table::{Error, FrameTable, Owner};
use hv_paging::mem::DirectMem;

/// The fixtures, and whether QEMU had an IOMMU.
const FIXTURES: [(&str, &str, bool); 7] = [
    ("q35-512m", include_str!("fixtures/q35-512m.txt"), false),
    ("q35-2g", include_str!("fixtures/q35-2g.txt"), false),
    ("q35-4g", include_str!("fixtures/q35-4g.txt"), false),
    (
        "q35-512m-iommu",
        include_str!("fixtures/q35-512m-iommu.txt"),
        true,
    ),
    (
        "q35-2g-iommu",
        include_str!("fixtures/q35-2g-iommu.txt"),
        true,
    ),
    (
        "q35-4g-iommu",
        include_str!("fixtures/q35-4g-iommu.txt"),
        true,
    ),
    (
        "q35-512m-tcg",
        include_str!("fixtures/q35-512m-tcg.txt"),
        false,
    ),
];

/// The frames below QEMU's default physical-address width, 40 bits.
const LIMIT: u64 = 1 << 28;

/// The frames that hv's memory takes in these tests: 16 MiB.
const HV_PAGES: u64 = 0x1000;

/// The registers of QEMU's `intel-iommu`, which its DMAR describes.
const IOMMU: Range = Range {
    start: 0xf_ed90,
    pages: 1,
};

/// A descriptor of a memory map: its UEFI memory type, first frame, and number of frames.
struct Descriptor<'a> {
    kind: &'a str,
    start: u64,
    pages: u64,
}

fn descriptors(map: &str) -> Vec<Descriptor<'_>> {
    let hex = |field: &str| u64::from_str_radix(field, 16).unwrap();
    let mut descriptors: Vec<_> = map
        .lines()
        .filter_map(|line| line.strip_prefix("MemoryMap,"))
        .map(|line| {
            let fields: Vec<_> = line
                .split(',')
                .map(|field| field.trim_matches('"'))
                .collect();
            let [kind, start, end, pages, _attributes] = fields[..] else {
                panic!("malformed descriptor: {line}");
            };
            let (start, end, pages) = (hex(start), hex(end), hex(pages));
            assert_eq!((start % 4096, end + 1 - start), (0, pages * 4096), "{line}");
            Descriptor {
                kind,
                start: start / 4096,
                pages,
            }
        })
        .collect();
    descriptors.sort_by_key(|d| d.start);
    descriptors
}

/// The region kind of a UEFI memory type, as `RegionKind` documents it.
fn kind(memory_type: &str) -> RegionKind {
    match memory_type {
        "Available" | "LoaderCode" | "LoaderData" | "BootServiceCode" | "BootServiceData" => {
            RegionKind::Ram
        }
        _ => RegionKind::Reserved,
    }
}

/// The regions of `map`, with adjacent ones of the same kind merged, and hv's memory at the start
/// of the largest RAM region.
fn regions(map: &str) -> Vec<Region> {
    let mut regions: Vec<Region> = Vec::new();
    for d in descriptors(map) {
        let kind = kind(d.kind);
        match regions.last_mut() {
            Some(last) if last.kind == kind && last.start + last.pages == d.start => {
                last.pages += d.pages;
            }
            _ => regions.push(Region {
                start: d.start,
                pages: d.pages,
                kind,
            }),
        }
    }
    let ram = (0..regions.len())
        .filter(|&i| regions[i].kind == RegionKind::Ram)
        .max_by_key(|&i| regions[i].pages)
        .unwrap();
    let hv = Region {
        start: regions[ram].start,
        pages: HV_PAGES,
        kind: RegionKind::Hv,
    };
    regions[ram].start += HV_PAGES;
    regions[ram].pages -= HV_PAGES;
    regions.insert(ram, hv);
    regions
}

fn owner(kind: RegionKind) -> Owner {
    match kind {
        RegionKind::Ram => Owner::Root,
        RegionKind::Hv => Owner::Hv,
        RegionKind::Reserved => Owner::Reserved,
    }
}

/// The frames of `start..end` that a test checks one by one: all of them, or the first and last
/// 4 GiB of frames of a longer range, such as the gap below a reserved range near the limit.
fn sample(start: u64, end: u64) -> impl Iterator<Item = u64> {
    const EDGE: u64 = 0x10_0000;
    let (head, tail) = if end - start <= 2 * EDGE {
        (end, end)
    } else {
        (start + EDGE, end - EDGE)
    };
    (start..head).chain(tail..end)
}

/// Memory through which the pool zeroes frames `first..first + 8`, the ones that the pool tests
/// deposit: a buffer that the tests never free.
fn memory(first: u64) -> DirectMem {
    let layout = Layout::from_size_align(8 * 0x1000, 0x1000).unwrap();
    // SAFETY: the layout has a nonzero size.
    let base = unsafe { alloc_zeroed(layout) } as u64;
    assert_ne!(base, 0);
    // SAFETY: the pool adopts only frames that the tests deposit, `first..first + 8`, which the
    // buffer holds at their address plus the offset.
    unsafe { DirectMem::new(base.wrapping_sub(first * 0x1000)) }
}

#[test]
fn the_table_gives_every_frame_its_regions_owner() {
    for (name, map, _) in FIXTURES {
        let regions = regions(map);
        assert!(region::check(&regions, LIMIT), "{name}");
        let table = FrameTable::new(&regions, LIMIT);
        let mut next = 0;
        for region in &regions {
            for frame in sample(next, region.start) {
                assert_eq!(
                    table.owner(frame),
                    Owner::Reserved,
                    "{name}: frame {frame:#x}"
                );
            }
            next = region.start + region.pages;
            for frame in sample(region.start, next) {
                assert_eq!(
                    table.owner(frame),
                    owner(region.kind),
                    "{name}: frame {frame:#x}"
                );
            }
        }
        for frame in sample(next, LIMIT) {
            assert_eq!(
                table.owner(frame),
                Owner::Reserved,
                "{name}: frame {frame:#x}"
            );
        }
    }
}

#[test]
fn the_runs_of_every_owner_tile_the_table_and_add_up_to_its_count() {
    for (name, map, _) in FIXTURES {
        let table = FrameTable::new(&regions(map), LIMIT);
        let mut runs: Vec<_> = [Owner::Hv, Owner::Root, Owner::Reserved]
            .into_iter()
            .flat_map(|owner| {
                let runs = table.runs(owner, LIMIT);
                for run in &runs {
                    assert_eq!(
                        table.run(run.start),
                        (owner, run.start + run.pages),
                        "{name}"
                    );
                }
                let pages: u64 = runs.iter().map(|run| run.pages).sum();
                assert_eq!(table.count(owner, LIMIT), pages, "{name}");
                runs
            })
            .collect();
        runs.sort_by_key(|run| run.start);
        let mut next = 0;
        for run in runs {
            assert_eq!(run.start, next, "{name}");
            next = run.start + run.pages;
        }
        assert_eq!(next, LIMIT, "{name}");
    }
}

#[test]
fn boot_reserves_firmware_ranges_and_keeps_the_iommu() {
    for (name, map, iommu) in FIXTURES {
        let regions = regions(map);
        let acpi: Vec<_> = descriptors(map)
            .iter()
            .filter(|d| d.kind.starts_with("ACPI"))
            .map(|d| Range {
                start: d.start,
                pages: d.pages,
            })
            .collect();
        let kept: &[Range] = if iommu { &[IOMMU] } else { &[] };
        let hv = regions.iter().find(|r| r.kind == RegionKind::Hv).unwrap();
        // The RAM right after hv's memory, which hv can also keep for itself.
        let ram = Range {
            start: hv.start + hv.pages,
            pages: 1,
        };
        let table = FrameTable::boot(&regions, LIMIT, &[ram], &acpi, kept).unwrap();
        for range in &acpi {
            assert_eq!(table.owner(range.start), Owner::Reserved, "{name}");
        }
        assert_eq!(table.owner(ram.start), Owner::Hv, "{name}");
        assert_eq!(table.owner(ram.start + 1), Owner::Root, "{name}");
        let expected = if iommu { Owner::Hv } else { Owner::Reserved };
        assert_eq!(table.owner(IOMMU.start), expected, "{name}");
        let first = Range {
            start: hv.start,
            pages: 1,
        };
        assert_eq!(
            FrameTable::boot(&regions, LIMIT, &[first], &[], &[]).err(),
            Some(Refusal::Hv(first)),
            "{name}"
        );
        assert_eq!(
            FrameTable::boot(&regions, LIMIT, &[], &[first], &[]).err(),
            Some(Refusal::Firmware(first)),
            "{name}"
        );
        assert_eq!(
            FrameTable::boot(&regions, LIMIT, &[], &[], &[ram]).err(),
            Some(Refusal::KeptRam(ram)),
            "{name}"
        );
        // The table's codes end at 4 GiB or at the end of the RAM, whichever is higher: on the TCG
        // map, the reserved range below 1 TiB takes none.
        let span = regions
            .iter()
            .filter(|r| r.kind != RegionKind::Reserved)
            .map(|r| r.start + r.pages)
            .fold(LOW_FRAMES, u64::max);
        let high = Range {
            start: span,
            pages: 1,
        };
        assert_eq!(
            FrameTable::boot(&regions, LIMIT, &[], &[], &[high]).err(),
            Some(Refusal::KeptAboveSpan { range: high, span }),
            "{name}"
        );
    }
}

#[test]
fn the_pool_takes_only_root_ram_and_conserves_frames() {
    for (name, map, _) in FIXTURES {
        let regions = regions(map);
        let ram: Vec<_> = regions
            .iter()
            .filter(|r| r.kind == RegionKind::Ram)
            .collect();
        let reserved = regions
            .iter()
            .find(|r| r.kind == RegionKind::Reserved)
            .unwrap();
        // Every large RAM region, the high RAM of the 4 GiB maps included, runs the scenario
        // on frames of its own.
        let large: Vec<_> = ram.iter().filter(|r| r.pages > 16).collect();
        assert!(!large.is_empty(), "{name}");
        for region in large {
            let mut frames = Frames::new(FrameTable::new(&regions, LIMIT), 8, memory(region.start));
            assert_eq!(
                frames.deposit(reserved.start),
                Err(Error::Invalid),
                "{name}"
            );
            assert_eq!(
                frames.share(reserved.start, 1),
                Err(Error::Invalid),
                "{name}"
            );
            for frame in region.start..region.start + 8 {
                assert_eq!(frames.deposit(frame), Ok(()), "{name}");
            }
            assert_eq!(
                frames.deposit(region.start + 8),
                Err(Error::InsufficientMemory),
                "{name}"
            );
            assert_eq!(frames.share(region.start + 8, 1), Ok(()), "{name}");
            let taken: Vec<_> = (0..8).map(|_| frames.take(2).unwrap()).collect();
            assert_eq!(frames.take(2), Err(Error::InsufficientMemory), "{name}");
            for &frame in &taken {
                assert!((region.start..region.start + 8).contains(&frame), "{name}");
                assert_eq!(
                    frames.table().owner(frame),
                    Owner::Pool { user: Some(2) },
                    "{name}"
                );
                assert_eq!(frames.release(frame, 2), Ok(()), "{name}");
            }
            let mut withdrawn: Vec<_> = (0..8).map(|_| frames.withdraw().unwrap()).collect();
            assert_eq!(frames.withdraw(), Err(Error::Invalid), "{name}");
            assert_eq!(frames.unshare(region.start + 8, 1), Ok(()), "{name}");
            withdrawn.sort();
            assert_eq!(
                withdrawn,
                (region.start..region.start + 8).collect::<Vec<_>>(),
                "{name}"
            );
            for r in &ram {
                for frame in r.start..r.start + r.pages {
                    assert_eq!(frames.table().owner(frame), Owner::Root, "{name}");
                }
            }
        }
    }
}
