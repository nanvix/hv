// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VT-d at boot (docs/architecture/boot.md, "VT-d first"): hv reads the remapping units and the
//! memory that devices keep using for DMA from the DMAR, checks that it leaves out none of the
//! processor's own units whose devices are there, then brings every unit up, translating with the
//! root identity domain, which maps every frame below its bound except hv's own.

use alloc::vec::Vec;

use hv_abi::boot::{PAGE_SIZE, UnsafeSettings};
use hv_boot::locks::Refused;
use hv_boot::locks::units::{self, IMAGING, Registers};
use hv_boot::map::holds_memory;
use hv_boot::regions::Region;
use hv_iommu::boot::{self, Resources};
use hv_iommu::dmar;
use hv_iommu::domain::Domain;
use hv_iommu::iommu::{DmaFault, Iommu};
use hv_iommu::mem::VtdMem;
use hv_iommu::refusal::{self, Queue, Refusal};
use hv_iommu::regs::{Mmio, Status};
use hv_iommu::unit;
use hv_mm::table::FrameTable;
use hv_mm::table::iommu::{Unit, register_bytes};
use hv_paging::hv::{Access, Cache, Segment};
use hv_paging::mem::FrameAlloc;
use hv_smp::startup::InitSent;

use crate::log::{error, info, warning};
use crate::{locks, memory, stop};

pub use hv_iommu::dmar::Dmar;

/// The most fault reports that `log_faults` takes at a time: a device that keeps faulting keeps
/// the units reporting.
const MAX_REPORTS: usize = 64;

/// hv's VT-d units, translating with the root identity domain.
pub type Vtd = Iommu<Mmio, VtdMem, PoolFrames>;

/// Takes the units and the RMRRs from `table`, the firmware's DMAR, as hv-iommu's verified
/// `dmar::take` decides: the units' registers must lie below `identity_end`, on the entry identity
/// map, where hv brings them up. Without a valid DMAR, hv refuses to start: VT-d is what keeps
/// devices out of its memory. So it does without a unit that catches every device, or where
/// `check_units` finds one missing, unless `unsafe_settings` lets it.
pub fn parse(table: Option<&[u8]>, identity_end: u64, unsafe_settings: UnsafeSettings) -> Dmar {
    let without_catch_all = unsafe_settings.flags & UnsafeSettings::VTD_WITHOUT_CATCH_ALL != 0;
    if without_catch_all {
        warning!(
            "hv.toml's unsafe_vtd_without_catch_all is set: a device that no VT-d unit lists \
             can reach any memory, hv's included (development only)"
        );
    }
    let dmar = match dmar::take(table, identity_end, without_catch_all) {
        Ok(dmar) => dmar,
        Err(refusal) => stop::fatal(|| error!("{refusal}")),
    };
    for (unit, window) in dmar.units.iter().zip(&dmar.windows) {
        info!(
            "VT-d unit at {:#x}, {:#x} bytes, segment {}, flags {:#x}",
            window.base,
            register_bytes(window.size),
            unit.segment,
            unit.flags
        );
    }
    for rmrr in &dmar.rmrrs {
        info!("DMAR reserves {:#x}..={:#x}", rmrr.base, rmrr.last);
    }
    let named = table.and_then(|table| dmar::unit_of(table, IMAGING));
    check_units(&dmar, named, identity_end, without_catch_all);
    dmar
}

/// Compares `dmar` with the registers that place the processor's own units, as hv-boot's verified
/// `units::check` decides, on a host bridge that hv knows. `named` is the base of the unit that
/// names the imaging unit in the DMAR, if one does. hv refuses to start where the DMAR leaves out
/// the unit of a device that's there, where one of these is off, or where hv can't tell where they
/// are, unless `without_catch_all` lets it, with a warning.
fn check_units(dmar: &Dmar, named: Option<u64>, identity_end: u64, without_catch_all: bool) {
    if !locks::known() {
        info!("VT-d: host bridge unknown, so its units aren't compared with the DMAR's");
        return;
    }
    let bases: Vec<u64> = dmar.units.iter().map(|unit| unit.base).collect();
    match units::check(&Platform { identity_end }, &bases, named) {
        Ok(None) => info!("VT-d: the DMAR lists the units of the processor's own devices"),
        Ok(Some(bar)) => warning!(
            "VT-d: IPUVTDBAR reads {bar:#x}, so hv takes the DMAR's word on the imaging unit's \
             VT-d unit"
        ),
        Err(refusal) if without_catch_all => warning!("VT-d: {refusal}"),
        Err(refusal) => stop::fatal(|| error!("{}", Refused(refusal))),
    }
}

/// The registers that place these units, on the entry identity map, which ends at `identity_end`.
struct Platform {
    identity_end: u64,
}

impl Registers for Platform {
    fn end(&self) -> u64 {
        self.identity_end
    }

    fn config(&self, function: u8, offset: u8) -> u32 {
        locks::config(function, offset)
    }

    fn memory(&self, address: u64) -> u64 {
        // SAFETY: `units::check` reads only registers of MCHBAR's window, which it found below
        // `identity_end`, where the entry tables map them, uncached under the MTRRs. Reading one
        // changes nothing.
        unsafe { core::ptr::read_volatile(address as *const u64) }
    }
}

/// The mappings of the IOMMUs' registers in hv's page tables, VT-d's units' or AMD-Vi's IOMMUs':
/// the frames that each one's register window, in `windows`, touches, at their identity addresses,
/// read-write, never executable, uncached, and global.
pub fn segments(windows: &[Unit]) -> Vec<Segment> {
    // `dmar::take` and `ivrs::take` keep every window below the entry identity map's end.
    windows
        .iter()
        .filter_map(Unit::frames)
        .map(|frames| Segment {
            virt: frames.start * PAGE_SIZE,
            phys: frames.start * PAGE_SIZE,
            pages: frames.pages,
            access: Access::ReadWrite,
            cache: Cache::Uncacheable,
            global: true,
        })
        .collect()
}

/// The first frame past those that the identity domain over `dmar`'s units maps, which hv-mm's
/// verified `FrameTable::domain_bound` takes from `table`, hv's frame table, and the DMAR's host
/// address width and RMRRs: the domain maps every frame below it except hv's, and no frame past
/// it.
pub fn bound(dmar: &Dmar, table: &FrameTable) -> u64 {
    table.domain_bound(u64::from(dmar.haw) + 1, &dmar.rmrrs)
}

/// Brings up every unit that `dmar` describes, translating with the root identity domain over
/// the frames below the domain's bound (`bound`) that `table`, hv's frame table, doesn't give hv.
/// The units' tables and queues come from the boot pool, the frames `pool`, which the units must
/// reach. `regions`, the memory map's, tell hv where it may read firmware's queue if it refuses.
/// hv has `_sent` its INIT first, since the units keep devices out of hv's memory, but not out of
/// the firmware's loop (`ap::init_others`).
pub fn start(
    _sent: InitSent,
    dmar: &Dmar,
    table: &FrameTable,
    regions: &[Region],
    pool: hv_boot::info::Frames,
) -> Vtd {
    if let Err(refusal) = refusal::check_pool_reach(dmar.haw, pool.end) {
        stop::fatal(|| error!("{refusal}"));
    }
    if let Err(refusal) = refusal::check_clflush(hv_intrinsics::cpu::cpuid(1, 0).edx) {
        stop::fatal(|| error!("{refusal}"));
    }
    // One frame, by its physical address, for the units' status words: unit `i`'s is its `i`-th,
    // and `dmar::take` takes at most `dmar::MAX_UNITS`, as many as the frame holds.
    let Some(words) = memory::alloc_frames(1) else {
        stop::fatal(|| error!("the boot pool can't spare VT-d's status words"))
    };
    let mut units = Vec::new();
    for (i, unit) in dmar.units.iter().enumerate() {
        let Some(frame) = memory::alloc_frames(1) else {
            stop::fatal(|| error!("the boot pool can't spare a VT-d queue"))
        };
        let word = words + 4 * i as u64;
        units.push(Resources {
            // SAFETY: the unit's registers are at its base, identity-mapped (`parse`) and
            // uncached under the MTRRs on the entry tables, then by hv's own (`paging::build`),
            // and only this unit's driver touches them.
            bus: unsafe { Mmio::new(unit.base as usize) },
            // SAFETY: the frames come from the boot pool, identity-mapped write-back for good, and
            // only VT-d uses them. Flushing is right whether or not the units snoop, and CPUID
            // reports CLFLUSH (checked above).
            mem: unsafe { VtdMem::new(0, true) },
            frame,
            // SAFETY: the boot pool is identity-mapped for good, as for `mem`, so `word` maps the
            // word. The word is hv's memory for good, which no partition reaches and which the
            // identity domain leaves out. Only this unit's queue names it, which `boot::start`
            // turns on with registers of its own.
            status: unsafe { Status::new(word as usize, word) },
        });
    }
    let bound = bound(dmar, table);
    let max_leaf = boot::largest_pages(&boot::read_caps(&units, dmar.haw));
    // SAFETY: as for the queues.
    let mem = unsafe { VtdMem::new(0, true) };
    let Ok(domain) = Domain::new(mem, PoolFrames, max_leaf, bound * PAGE_SIZE) else {
        stop::fatal(|| error!("the boot pool can't spare the identity domain's root"))
    };
    // SAFETY: as for the queues. Every unit's status word is its own queue's, in the boot pool,
    // which hv never takes back, so nothing else uses the word even if VT-d doesn't come up. The
    // tables that the units walk take their frames from the domain's `PoolFrames`, which hands
    // each frame out once and never takes one back, so they keep them even if VT-d doesn't come
    // up or the `Iommu` is dropped.
    let started =
        unsafe { boot::start(units, dmar.haw, domain, VtdMem::new(0, true), table, bound) };
    match started {
        Ok(iommu) => {
            info!(
                "VT-d: identity domain on every unit ({}), over the frames below {bound:#x} but \
                 hv's",
                iommu.count()
            );
            iommu
        }
        Err(boot::Error::Unit(index, unit::Error::FirmwareQueue { iqa, head, tail })) => {
            let queue = firmware_queue(iqa, head, tail, dmar.identity_end, regions);
            stop::fatal(|| error!("{}", Refusal::FirmwareQueue { index, queue }))
        }
        Err(error) => stop::fatal(|| error!("{}", Refusal::Start(error))),
    }
}

/// What hv finds of the invalidation queue that a unit keeps on, from its IQA_REG `iqa`,
/// IQH_REG `head`, and IQT_REG `tail`: the unit hasn't fetched every descriptor, or it keeps the
/// queue on although it has, as QEMU's does unless the last descriptor was a wait. hv then reads
/// that descriptor's type from the queue on the entry identity map, which ends at
/// `identity_end`, only if the memory map's `regions` list it as memory that a read can't disturb
/// (`plain_memory`), since IQA_REG may point anywhere. hv doesn't add a wait of its own to
/// firmware's queue (confirmed by the owner, 2026-12-03; revisited on the test machine).
fn firmware_queue(iqa: u64, head: u64, tail: u64, identity_end: u64, regions: &[Region]) -> Queue {
    if head != tail {
        return Queue::Unfetched { head, tail };
    }
    let at = refusal::last_descriptor(iqa, head);
    if at.checked_add(8).is_none_or(|end| end > identity_end) || !plain_memory(regions, at, 8) {
        return Queue::Unread { at };
    }
    // SAFETY: the entry identity map reaches the descriptor, in memory that the memory map lists
    // as RAM, so the read has no side effect, and the unit fetched the descriptor already.
    let lo = unsafe { core::ptr::read_volatile(at as *const u64) };
    Queue::Last {
        at,
        kind: refusal::descriptor_kind(lo),
    }
}

/// Whether the memory map's `regions` list all of `start..start + len` as memory that a read
/// can't disturb: RAM, hv's memory, ACPI's, or persistent or special-purpose memory, but not a
/// reserved range or the firmware's MMIO, which may be a device's registers, nor unusable memory.
fn plain_memory(regions: &[Region], start: u64, len: u64) -> bool {
    regions.iter().any(|region| {
        let base = region.start * PAGE_SIZE;
        let end = (region.start + region.pages) * PAGE_SIZE;
        base <= start
            && start.checked_add(len).is_some_and(|last| last <= end)
            && holds_memory(region.kind)
    })
}

/// Logs a report from the units' fault registers (`Iommu::next_fault`).
pub fn log(report: DmaFault) {
    match report {
        DmaFault::Recorded { unit, fault } => error!(
            "VT-d unit {unit}: DMA {} of page {:#x} by {:#06x} faulted, reason {:#x}",
            if fault.read { "read" } else { "write" },
            fault.page,
            fault.source_id,
            fault.reason
        ),
        DmaFault::Lost { unit } => {
            error!("VT-d unit {unit} dropped faults: its fault-recording registers were full")
        }
    }
}

/// Logs the faults that the units reported, at most `MAX_REPORTS`, clears their records, and
/// returns how many recorded faults it logged.
pub fn log_faults(iommu: &mut Vtd) -> usize {
    let mut logged = 0;
    for _ in 0..MAX_REPORTS {
        let Some(report) = iommu.next_fault() else {
            break;
        };
        if matches!(report, DmaFault::Recorded { .. }) {
            logged += 1;
        }
        log(report);
    }
    logged
}

/// Frames for VT-d's tables, from the boot pool, one at a time: the pool hands each frame out
/// once, 4-KByte-aligned, and never takes it back.
pub struct PoolFrames;

impl FrameAlloc for PoolFrames {
    fn alloc(&mut self) -> Option<u64> {
        memory::alloc_frames(1)
    }

    fn release(&mut self, _frame: u64) {}
}
