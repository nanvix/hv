// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::alloc::{Layout, alloc_zeroed, dealloc};

use hv_mm::region::{Region, RegionKind};
use hv_mm::table::build::Range;
use hv_mm::table::{FrameTable, Owner};

use super::*;
use crate::amdvi::command::{all, completion_wait, devtab, domain_pages};
use crate::amdvi::events::{Access, Event, Log};
use crate::amdvi::regs::{self, CONTROL, DEV_TAB, EFR, EVENT_OVERFLOW};
use crate::amdvi::sim::{Sim, Word};
use crate::amdvi::unit::Regs;
use crate::amdvi::viommu;
use crate::mem::VtdMem;
use crate::regs::sim::{HostFrames, host_clflush};

const TABLE: Layout = match Layout::from_size_align(0x20_0000, 0x1000) {
    Ok(layout) => layout,
    Err(_) => panic!("table layout"),
};

/// EFR's IASup (bit 6), vIommuSup (bit 55), and HATS's reserved encoding (bits 11:10).
const IA_SUP: u64 = 1 << 6;
const VIOMMU_SUP: u64 = 1 << 55;
const HATS_RESERVED: u64 = 3 << 10;

/// The device table's 2 MBytes in host memory, at a 4-KByte-aligned host address.
struct Table(*mut u8);

impl Table {
    fn alloc() -> Table {
        // SAFETY: `TABLE` isn't zero-sized.
        let table = unsafe { alloc_zeroed(TABLE) };
        assert!(!table.is_null(), "out of memory");
        Table(table)
    }

    fn base(&self) -> u64 {
        self.0 as u64
    }

    /// Word `w` of DeviceID `d`'s entry.
    fn word(&self, d: u64, w: u64) -> u64 {
        // SAFETY: the entry's 32 bytes lie in the table.
        unsafe { (self.0.add((32 * d + 8 * w) as usize) as *const u64).read_volatile() }
    }
}

impl Drop for Table {
    fn drop(&mut self) {
        // SAFETY: `alloc` allocated the table with `TABLE`.
        unsafe { dealloc(self.0, TABLE) }
    }
}

/// A simulated IOMMU whose EFR reads `efr`.
fn sim(efr: u64) -> Sim {
    let sim = Sim::default();
    (&sim).write64(EFR, efr);
    sim
}

/// Brings AMD-Vi up on `sims`' IOMMUs, each with a 16-KByte window, its own frames, and its word
/// of `words`, with the device table `table`, at `table` plus `skew`, over the frames below 0x800
/// but hv's 0x100 to 0x10f and the page of all ones at 0x200. It returns the IOMMUs' frames too,
/// which must outlive them.
fn bring_up<'a>(
    sims: &'a [Sim],
    words: &[Word],
    table: &Table,
    skew: u64,
    sysmgt: &[u8],
) -> (
    Result<AmdVi<&'a Sim, VtdMem, HostFrames>, Error>,
    HostFrames,
) {
    let hv = [Region {
        start: 0x100,
        pages: 0x10,
        kind: RegionKind::Hv,
    }];
    let frames = FrameTable::new(&hv, 0x10_0000);
    let over = Over {
        viommu: false,
        frames: &frames,
        ones: Some(0x200),
        bound: 0x800,
    };
    bring_up_over(sims, words, table, skew, sysmgt, over)
}

/// What `bring_up_over` brings AMD-Vi up over: whether each IOMMU's function has a vIOMMU block,
/// and the frame table, the page of all ones, and the bound, which `platform::start` takes.
struct Over<'a> {
    viommu: bool,
    frames: &'a FrameTable,
    ones: Option<u64>,
    bound: u64,
}

/// `bring_up`, over what `over` gives.
fn bring_up_over<'a>(
    sims: &'a [Sim],
    words: &[Word],
    table: &Table,
    skew: u64,
    sysmgt: &[u8],
    over: Over,
) -> (
    Result<AmdVi<&'a Sim, VtdMem, HostFrames>, Error>,
    HostFrames,
) {
    let mut frames = HostFrames::new(2 * sims.len());
    let iommus = sims
        .iter()
        .zip(words)
        .map(|(sim, word)| {
            let (frame, evt_log) = (frames.alloc().unwrap(), frames.alloc().unwrap());
            // SAFETY: the frame is a host page that only this IOMMU's command buffer uses.
            let mut mem = unsafe { VtdMem::new(0, false) };
            mem.adopt(frame);
            Resources {
                regs: Regs::new(sim, true),
                window: 0x4000,
                hat_dis: false,
                viommu: over.viommu,
                mem,
                frame,
                // SAFETY: the frame is a host page, which `frames` keeps for as long as the
                // IOMMU, and which only the simulated IOMMU writes.
                log: unsafe { Log::new(evt_log as usize, evt_log) },
                store: word.store(),
            }
        })
        .collect();
    // SAFETY: the tables' frames are host pages that only the domain uses.
    let mem = unsafe { VtdMem::new(0, host_clflush()) };
    let domain = Domain::new(mem, HostFrames::new(64), 3, 1 << 48).unwrap();
    // SAFETY: each IOMMU has frames and a word of its own, in host memory, and the device table's
    // frames are host memory that only this test uses. The simulated IOMMUs read the pages only
    // while hv submits.
    let started = unsafe {
        let dev_mem = VtdMem::new(0, false);
        start(
            iommus,
            domain,
            dev_mem,
            table.base() + skew,
            sysmgt,
            over.frames,
            over.ones,
            over.bound,
            Ghost::assume_new(),
        )
    };
    (started, frames)
}

#[test]
fn brings_every_iommu_up_through_one_device_table() {
    let sims = [sim(IA_SUP), sim(IA_SUP)];
    let words = [Word::alloc(), Word::alloc()];
    let table = Table::alloc();
    let mut sysmgt = vec![0u8; dte::ENTRIES as usize];
    sysmgt[0x18] = 2;
    let (started, _frames) = bring_up(&sims, &words, &table, 0, &sysmgt);
    let amdvi = started.unwrap();
    assert_eq!((amdvi.count(), amdvi.bound()), (2, 0x800));
    for (sim, word) in sims.iter().zip(&words) {
        assert_eq!(sim.reg(DEV_TAB), regs::dev_tab(table.base()));
        assert_eq!(sim.reg(CONTROL) & regs::CONTROL_ON, regs::CONTROL_ON);
        assert_eq!(
            *sim.fetched.borrow(),
            [all(), completion_wait(word.addr(), 1)]
        );
    }
    // Every DeviceID goes to the domain's root, with its SysMgt.
    let lo = table.word(0, 0);
    assert_eq!(lo & 0x6000_0000_0000_0fff, 0x6000_0000_0000_0803);
    assert_ne!(lo & 0x000f_ffff_ffff_f000, 0);
    assert_eq!(
        [table.word(0x18, 0), table.word(0x18, 1)],
        [lo, (2 << 40) | 1]
    );
    assert_eq!([table.word(0xffff, 0), table.word(0xffff, 1)], [lo, 1]);
}

#[test]
fn checks_every_iommu_before_it_writes_any() {
    let sims = [sim(IA_SUP), sim(IA_SUP | HATS_RESERVED)];
    let words = [Word::alloc(), Word::alloc()];
    let table = Table::alloc();
    let sysmgt = vec![0u8; dte::ENTRIES as usize];
    let (started, _frames) = bring_up(&sims, &words, &table, 0, &sysmgt);
    assert_eq!(
        started.err(),
        Some(Error::Iommu(1, Refusal::Hats { levels: None }))
    );
    for sim in &sims {
        assert_eq!((sim.reg(DEV_TAB), sim.reg(CONTROL)), (0, 0));
    }
    assert_eq!(table.word(0, 0), 0);
}

#[test]
fn refuses_what_it_cant_use() {
    let sims = [sim(IA_SUP)];
    let words = [Word::alloc()];
    let table = Table::alloc();
    let mut sysmgt = vec![0u8; dte::ENTRIES as usize];
    let refused =
        |sims: &[Sim], skew, sysmgt: &[u8]| bring_up(sims, &words, &table, skew, sysmgt).0.err();
    assert_eq!(refused(&[], 0, &sysmgt), Some(Error::NoIommu));
    assert_eq!(refused(&sims, 8, &sysmgt), Some(Error::Resources));
    sysmgt[0x18] = 4;
    assert_eq!(refused(&sims, 0, &sysmgt), Some(Error::Resources));
    // A bound past the frame table.
    let over = Over {
        viommu: false,
        frames: &FrameTable::new(&[], 0x10_0000),
        ones: None,
        bound: 0x10_0001,
    };
    let (started, _frames) = bring_up_over(&sims, &words, &table, 0, &vec![0; sysmgt.len()], over);
    assert_eq!(started.err(), Some(Error::Ranges));
    assert_eq!((sims[0].reg(DEV_TAB), sims[0].reg(CONTROL)), (0, 0));
}

#[test]
fn hides_reveals_and_drains_every_iommu() {
    let sims = [sim(IA_SUP), sim(IA_SUP)];
    let words = [Word::alloc(), Word::alloc()];
    let table = Table::alloc();
    let sysmgt = vec![0u8; dte::ENTRIES as usize];
    let (started, _frames) = bring_up(&sims, &words, &table, 0, &sysmgt);
    let mut amdvi = started.unwrap();
    // A frame below the bound, outside hv's runs and the page of all ones, which the domain maps.
    assert_eq!(amdvi.hide(0x300), Ok(()));
    assert_eq!(amdvi.drain(), Ok(()));
    for (sim, word) in sims.iter().zip(&words) {
        assert_eq!(
            *sim.fetched.borrow(),
            [
                all(),
                completion_wait(word.addr(), 1),
                domain_pages(dte::DOMAIN),
                completion_wait(word.addr(), 2),
            ]
        );
    }
    amdvi.reveal(0x300);
    // A request that fails names its IOMMU, after the ones before it drained.
    sims[1].halted.set(true);
    assert_eq!(
        amdvi.drain(),
        Err(Failed {
            iommu: 1,
            error: queue::Error::Halted,
        })
    );
    assert_eq!(sims[0].fetched.borrow().len(), 6);
}

#[test]
fn invalidates_the_entry_on_every_iommu() {
    let sims = [sim(IA_SUP), sim(IA_SUP)];
    let words = [Word::alloc(), Word::alloc()];
    let table = Table::alloc();
    let sysmgt = vec![0u8; dte::ENTRIES as usize];
    let (started, _frames) = bring_up(&sims, &words, &table, 0, &sysmgt);
    let mut amdvi = started.unwrap();
    assert_eq!(amdvi.invalidate_entry(0x0020), Ok(()));
    for (sim, word) in sims.iter().zip(&words) {
        assert_eq!(
            *sim.fetched.borrow(),
            [
                all(),
                completion_wait(word.addr(), 1),
                devtab(0x0020),
                completion_wait(word.addr(), 2),
            ]
        );
    }
    // A request that fails names its IOMMU, after the ones before it completed theirs.
    sims[1].halted.set(true);
    assert_eq!(
        amdvi.invalidate_entry(0x0018),
        Err(Failed {
            iommu: 1,
            error: queue::Error::Halted,
        })
    );
    assert_eq!(
        sims[0].fetched.borrow()[4..],
        [devtab(0x0018), completion_wait(words[0].addr(), 3)]
    );
}

#[test]
fn takes_the_iommus_reports_in_iommu_order() {
    let sims = [sim(IA_SUP), sim(IA_SUP)];
    let words = [Word::alloc(), Word::alloc()];
    let table = Table::alloc();
    let sysmgt = vec![0u8; dte::ENTRIES as usize];
    let (started, _frames) = bring_up(&sims, &words, &table, 0, &sysmgt);
    let mut amdvi = started.unwrap();
    assert_eq!(amdvi.next_fault(), None);
    // IO_PAGE_FAULTs at pages that aren't present, then an overflow of IOMMU 1's log.
    sims[1].log_event(2 << 60 | 0x20, 0x2000);
    sims[0].log_event(2 << 60 | 0x18, 0x1000);
    sims[1].set_status(EVENT_OVERFLOW);
    let fault = |iommu, device, addr| {
        let event = Event::PageFault {
            device,
            addr,
            access: Access::Memory(None),
            present: false,
            permission: false,
            reserved: false,
        };
        Some(Fault {
            iommu,
            report: Report::Logged(event),
        })
    };
    assert_eq!(amdvi.next_fault(), fault(0, 0x18, 0x1000));
    assert_eq!(amdvi.next_fault(), fault(1, 0x20, 0x2000));
    assert_eq!(
        amdvi.next_fault(),
        Some(Fault {
            iommu: 1,
            report: Report::Lost,
        })
    );
    assert_eq!(amdvi.next_fault(), None);
}

/// Whether an IOMMU that walks the identity domain's 4-level tables at `table` reaches frame `f`
/// (§2.2.3): through present entries (PR, bit 0), each naming the table one level down (Next
/// Level, bits 11:9), down to one with Next Level 0, which maps a page.
fn reaches(mut table: u64, f: u64) -> bool {
    let addr = f << 12;
    for level in (1..=4).rev() {
        let at = table + ((addr >> (12 + 9 * (level - 1))) & 0x1ff) * 8;
        // SAFETY: the domain's tables are host pages, which the `AmdVi` under test holds.
        let entry = unsafe { (at as *const u64).read_volatile() };
        if entry & 1 == 0 {
            return false;
        }
        if entry & 0xe00 == 0 {
            return true;
        }
        table = entry & 0x000f_ffff_ffff_f000;
    }
    unreachable!("a present entry at level 1 maps a page")
}

#[test]
fn keeps_the_viommus_enabled_regions_out_of_the_domain() {
    // An IOMMU with the vIOMMU, whose function's only capability is a vIOMMU block that enables
    // the Virtual Function MMIO region at 256 MBytes and its Control region at 512 MBytes.
    let sims = [sim(IA_SUP | VIOMMU_SUP)];
    let mut config = sims[0].config.borrow_mut();
    config.insert(viommu::COMMAND_STATUS, viommu::CAP_LIST);
    config.insert(viommu::CAP_POINTER, 0x40);
    config.insert(0x40, 0x0118_0009);
    config.insert(0x40 + viommu::VF_LOW, 0x1000_0001);
    config.insert(0x40 + viommu::CNTL_LOW, 0x2000_0001);
    drop(config);
    let blocks = viommu::find(&sims[0], 0x10).unwrap();
    let kept = viommu::units(0x10, &blocks).unwrap();
    // The frame table makes them hv's, as it makes the register windows, so the root's tables,
    // which map only the root's frames and reserved ones, leave them out. RAM ends below them.
    let ram = [Region {
        start: 0,
        pages: 0x1_0000,
        kind: RegionKind::Ram,
    }];
    let image = [Range {
        start: 0x100,
        pages: 0x10,
    }];
    let frames = FrameTable::boot_iommu(&ram, 0x10_0000, &image, &[], &kept).unwrap();
    for frame in [0x1_0000, 0x1_ffff, 0x2_0000, 0x2_03ff] {
        assert_eq!(frames.owner(frame), Owner::Hv, "{frame:#x}");
    }
    // The identity domain, over the frames below the bound but the frame table's hv frames,
    // leaves them out too.
    let bound = 0x2_0800;
    let words = [Word::alloc()];
    let table = Table::alloc();
    let sysmgt = vec![0u8; dte::ENTRIES as usize];
    let over = Over {
        viommu: !blocks.is_empty(),
        frames: &frames,
        ones: None,
        bound,
    };
    let (started, _frames) = bring_up_over(&sims, &words, &table, 0, &sysmgt, over);
    let _amdvi = started.unwrap();
    let root = table.word(0, 0) & 0x000f_ffff_ffff_f000;
    for frame in [0xffff, 0x2_0400, 0x2_07ff] {
        assert!(reaches(root, frame), "{frame:#x}");
    }
    for frame in [0x100, 0x1_0000, 0x1_8000, 0x1_ffff, 0x2_0000, 0x2_03ff] {
        assert!(!reaches(root, frame), "{frame:#x}");
    }
}
