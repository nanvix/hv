// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::cell::Cell;
use std::vec::Vec;

use hv_mm::region::{Region, RegionKind};

use super::*;
use crate::caps::Unsupported;
use crate::mem::VtdMem;
use crate::regs::TE;
use crate::regs::sim::{HostFrames, QEMU_HAW_FIELD, Sim, Word, host_clflush};

/// Memory for tables and queues in host pages, which it reaches at their addresses, and which
/// flushes its writes if the host has `clflush`.
fn host_mem() -> VtdMem {
    // SAFETY: the tests' frames are host pages that only their tables and queues use, and the
    // memory flushes only where CPUID reports `clflush`.
    unsafe { VtdMem::new(0, host_clflush()) }
}

/// An empty domain below 2^48 in host pages, with 1 GiB pages.
fn domain() -> Domain<SecondStage, VtdMem, HostFrames> {
    Domain::new(host_mem(), HostFrames::new(1024), 3, 1 << 48).unwrap()
}

/// The 8 bytes at host address `addr`, in a table.
fn read(addr: u64) -> u64 {
    // SAFETY: the tables are host pages, which the domain or the VT-d under test holds.
    unsafe { (addr as *const u64).read_volatile() }
}

/// The level of the page that maps `addr` to itself in the 4-level tables at `table`, read from
/// memory as a unit reads them (§3.7), or `None` if no page maps `addr`.
fn walk(mut table: u64, addr: u64) -> Option<u64> {
    let address = 0x000f_ffff_ffff_f000;
    for level in (1..=4).rev() {
        let shift = 12 + 9 * (level - 1);
        let entry = read(table + ((addr >> shift) & 0x1ff) * 8);
        if entry & 3 == 0 {
            return None;
        }
        if level == 1 || entry & 0x80 != 0 {
            assert_eq!(entry & 3, 3, "the page of {addr:#x} isn't read-write");
            let page = !((1u64 << shift) - 1);
            assert_eq!(
                entry & address & page,
                addr & page,
                "{addr:#x} isn't mapped to itself"
            );
            return Some(level);
        }
        table = entry & address;
    }
    unreachable!()
}

/// What a unit that translates with the root table at `root` does with a request from
/// requester 0 to `addr`, as `walk` says, through the root and context entries in memory
/// (§3.4).
fn translate(root: u64, addr: u64) -> Option<u64> {
    let address = 0x000f_ffff_ffff_f000;
    let context = read(root) & address;
    walk(read(context) & address, addr)
}

/// hv's frame table below 2^48, which gives hv the `pages` frames from `start`.
fn table(start: u64, pages: u64) -> FrameTable {
    let hv = [Region {
        start,
        pages,
        kind: RegionKind::Hv,
    }];
    FrameTable::new(&hv[..(pages > 0) as usize], 1 << 36)
}

/// Brings VT-d up on the simulated units `sims`, whose waits write `words`, with queue frames
/// from `queues`. The domain, below 2^48, maps every frame below `bound` but those that the
/// frame table `hv` gives hv, and its allocator gives the root and context tables their frames.
fn boot<'a>(
    sims: &'a [Sim],
    words: &[Word],
    queues: &mut HostFrames,
    hv: &FrameTable,
    bound: u64,
) -> Result<Iommu<&'a Sim, VtdMem, HostFrames>, Error> {
    boot_but(sims, words, queues, hv, None, bound)
}

/// Brings VT-d up as `boot` does, with the page of all ones `ones`.
fn boot_but<'a>(
    sims: &'a [Sim],
    words: &[Word],
    queues: &mut HostFrames,
    hv: &FrameTable,
    ones: Option<u64>,
    bound: u64,
) -> Result<Iommu<&'a Sim, VtdMem, HostFrames>, Error> {
    let mut units = Vec::new();
    for (sim, word) in sims.iter().zip(words) {
        units.push(Resources {
            bus: sim,
            mem: host_mem(),
            frame: queues.alloc().unwrap(),
            status: word.status(),
        });
    }
    let max_leaf = largest_pages(&read_caps(&units, QEMU_HAW_FIELD));
    let domain = Domain::new(host_mem(), HostFrames::new(1024), max_leaf, 1 << 48).unwrap();
    // SAFETY: each test gives every unit a fresh word of its own and builds no waits of its own,
    // and its memories, `VtdMem`s, free nothing when dropped; the simulated units read them
    // through the CPU's caches, flushed or not. The simulated units walk no translation tables.
    unsafe { start(units, QEMU_HAW_FIELD, domain, host_mem(), hv, ones, bound) }
}

#[test]
fn maps_every_frame_but_those_that_it_keeps() {
    let mut d = domain();
    let keep = [
        Frames {
            start: 0x100,
            end: 0x180,
        },
        Frames {
            start: 0x4_0000,
            end: 0x4_0001,
        },
    ];
    assert_eq!(map_identity(&mut d, &keep, 1 << 36), Ok(()));
    let root = d.root();
    assert_eq!(walk(root, 0xf_f000), Some(1));
    assert_eq!(walk(root, 0x10_0000), None);
    assert_eq!(walk(root, 0x17_f000), None);
    assert_eq!(walk(root, 0x18_0000), Some(1));
    assert_eq!(walk(root, 0x20_0000), Some(2));
    assert_eq!(walk(root, 0x3fe0_0000), Some(2));
    assert_eq!(walk(root, 0x4000_0000), None);
    assert_eq!(walk(root, 0x4000_1000), Some(1));
    assert_eq!(walk(root, 0x4020_0000), Some(2));
    assert_eq!(walk(root, 0x8000_0000), Some(3));
    assert_eq!(walk(root, (1 << 48) - 0x1000), Some(3));
}

#[test]
fn maps_nothing_past_the_bound() {
    let mut d = domain();
    assert_eq!(map_identity(&mut d, &[], 0x8_0001), Ok(()));
    let root = d.root();
    assert_eq!(walk(root, 0x4000_0000), Some(3));
    assert_eq!(walk(root, 0x8000_0000), Some(1));
    assert_eq!(walk(root, 0x8000_1000), None);
}

#[test]
fn refuses_ranges_that_it_cannot_map() {
    let range = |start, end| Frames { start, end };
    let cases: [(&[Frames], u64); 5] = [
        (&[range(0x100, 0x200), range(0x180, 0x300)], 1 << 36),
        (&[range(0x200, 0x300), range(0x100, 0x180)], 1 << 36),
        (&[range(0x100, 0x100)], 1 << 36),
        (&[range(0x100, 0x200)], 0x180),
        (&[], (1 << 36) + 1),
    ];
    for (keep, bound) in cases {
        assert_eq!(
            map_identity(&mut domain(), keep, bound),
            Err(Error::Ranges),
            "{keep:x?} below {bound:#x}"
        );
    }
}

#[test]
fn starts_every_unit_with_the_identity_domain() {
    let sims = [Sim::default(), Sim::default()];
    let words = [Word::alloc(), Word::alloc()];
    let mut queues = HostFrames::new(2);
    let iommu = boot(&sims, &words, &mut queues, &table(0x100, 0x80), 1 << 36).unwrap();
    assert_eq!((iommu.count(), iommu.bound()), (2, 1 << 36));
    let root = iommu.root();
    for sim in &sims {
        assert_eq!(sim.rta.get(), root);
        assert_eq!(sim.gsts.get() & TE, TE);
    }
    assert_eq!(translate(root, 0xf_f000), Some(1));
    assert_eq!(translate(root, 0x10_0000), None);
    assert_eq!(translate(root, 0x8000_0000), Some(3));
}

/// No device may rewrite the page of all ones, which the root reads at the PCI functions that hv
/// hides. It isn't hv's in the frame table, but reserved: here, the last page of hv's pool.
#[test]
fn leaves_out_the_page_of_all_ones() {
    let sims = [Sim::default()];
    let start = |hv: FrameTable, ones| {
        let mut queues = HostFrames::new(1);
        let iommu = boot_but(
            &sims,
            &[Word::alloc()],
            &mut queues,
            &hv,
            Some(ones),
            1 << 20,
        )?;
        Ok(iommu.root())
    };
    let root = start(table(0x100, 0x7f), 0x17f).unwrap();
    assert_eq!(translate(root, 0x17_e000), None);
    assert_eq!(translate(root, 0x17_f000), None);
    assert_eq!(translate(root, 0x18_0000), Some(1));
    // Past the bound, the domain maps nothing anyway.
    assert!(start(table(0x100, 0x7f), 1 << 20).is_ok());
    // A page that the table gives hv can't be it.
    assert_eq!(start(table(0x100, 0x80), 0x17f), Err(Error::Ranges));
}

#[test]
fn takes_the_largest_pages_that_every_unit_supports() {
    let sims = [
        Sim::default(),
        Sim {
            missing_cap: Cell::new(1 << 35),
            ..Sim::default()
        },
    ];
    let words = [Word::alloc(), Word::alloc()];
    let mut queues = HostFrames::new(2);
    // The domain maps only the first 2 GiB.
    let iommu = boot(&sims, &words, &mut queues, &table(0, 0), 0x8_0000).unwrap();
    let root = iommu.root();
    assert_eq!(translate(root, 0x4000_0000), Some(2));
    assert_eq!(translate(root, 0x7fe0_0000), Some(2));
    assert_eq!(translate(root, 0x8000_0000), None);
}

#[test]
fn refuses_units_that_it_cannot_start() {
    let words = [Word::alloc()];
    let mut queues = HostFrames::new(2);
    assert_eq!(
        boot(&[], &[], &mut queues, &table(0, 0), 1 << 36).err(),
        Some(Error::NoUnit)
    );
    let rwbf = [Sim {
        extra_cap: Cell::new(1 << 4),
        ..Sim::default()
    }];
    assert_eq!(
        boot(&rwbf, &words, &mut queues, &table(0, 0), 1 << 36).err(),
        Some(Error::Unit(
            0,
            unit::Error::Unsupported(Unsupported::WriteBufferFlush)
        ))
    );
    // The error names the unit that refused, by its index.
    let words = [Word::alloc(), Word::alloc()];
    let mut queues = HostFrames::new(2);
    let second = [
        Sim::default(),
        Sim {
            extra_cap: Cell::new(1 << 4),
            ..Sim::default()
        },
    ];
    assert_eq!(
        boot(&second, &words, &mut queues, &table(0, 0), 1 << 36).err(),
        Some(Error::Unit(
            1,
            unit::Error::Unsupported(Unsupported::WriteBufferFlush)
        ))
    );
}

#[test]
fn takes_no_unit_over_if_one_lacks_the_domains_pages() {
    // The domain uses 1-GByte pages, which the second unit lacks.
    let sims = [
        Sim::default(),
        Sim {
            missing_cap: Cell::new(1 << 35),
            ..Sim::default()
        },
    ];
    let words = [Word::alloc(), Word::alloc()];
    let mut queues = HostFrames::new(2);
    let units: Vec<_> = sims
        .iter()
        .zip(&words)
        .map(|(sim, word)| Resources {
            bus: sim,
            mem: host_mem(),
            frame: queues.alloc().unwrap(),
            status: word.status(),
        })
        .collect();
    // SAFETY: as in `boot`.
    let r = unsafe {
        start(
            units,
            QEMU_HAW_FIELD,
            domain(),
            host_mem(),
            &table(0, 0),
            None,
            1 << 36,
        )
    };
    assert_eq!(r.err(), Some(Error::Unfit));
    for sim in &sims {
        assert!(sim.commands.borrow().is_empty());
        assert_eq!(sim.fectl.get(), 0);
    }
}

#[test]
fn refuses_units_that_dont_reach_every_mapped_frame() {
    // MGAW 39 (CAP_REG bits 21:16 hold 38): the unit translates DMA below 512 GiB alone.
    let narrow = [Sim {
        missing_cap: Cell::new(9 << 16),
        ..Sim::default()
    }];
    let words = [Word::alloc()];
    let mut queues = HostFrames::new(2);
    assert_eq!(
        boot(&narrow, &words, &mut queues, &table(0, 0), (1 << 27) + 1).err(),
        Some(Error::GuestWidth)
    );
    assert!(narrow[0].commands.borrow().is_empty());
    let iommu = boot(&narrow, &words, &mut queues, &table(0, 0), 1 << 27).unwrap();
    assert_eq!(iommu.count(), 1);
}

#[test]
fn refuses_a_bound_past_the_frame_table() {
    let sims = [Sim::default()];
    let words = [Word::alloc()];
    let mut queues = HostFrames::new(2);
    let small = FrameTable::new(&[], 0x10_0000);
    assert_eq!(
        boot(&sims, &words, &mut queues, &small, 0x10_0001).err(),
        Some(Error::Ranges)
    );
    assert!(sims[0].commands.borrow().is_empty());
}
