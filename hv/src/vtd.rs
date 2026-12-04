// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VT-d at boot (docs/architecture/boot.md, "VT-d first"): hv reads the remapping units and the
//! memory that devices keep using for DMA from the DMAR, then brings every unit up, translating
//! with the root identity domain, which maps every frame below its bound except hv's own.

use alloc::vec::Vec;

use hv_abi::boot::{PAGE_SIZE, UnsafeSettings};
use hv_acpi::dmar::{self, RemappingStructure};
use hv_boot::map::{FirmwareKind, Kind};
use hv_boot::regions::Region;
use hv_iommu::boot::{self, Frames, Resources};
use hv_iommu::domain::Domain;
use hv_iommu::drhd::{self, Drhd};
use hv_iommu::iommu::{DmaFault, Iommu};
use hv_iommu::mem::VtdMem;
use hv_iommu::regs::{Mmio, Status};
use hv_iommu::unit;
use hv_mm::table::dmar::{Rmrr, Unit, register_bytes};
use hv_mm::table::{FrameTable, Owner};
use hv_paging::hv::{Access, Cache, Segment};
use hv_paging::mem::FrameAlloc;

use crate::log::{error, info, warning};
use crate::{memory, stop};

/// The most units that hv drives: their status words share a frame.
const MAX_UNITS: usize = (PAGE_SIZE / 4) as usize;

/// The widest addresses, in bits, that the identity domain's 4-level tables translate.
const DOMAIN_BITS: u64 = 48;

/// The most fault reports that `log_faults` takes at a time: a device that keeps faulting keeps
/// the units reporting.
const MAX_REPORTS: usize = 64;

/// CPUID.01H:EDX\[19\]: the processor has CLFLUSH, which VT-d's table memory flushes its writes
/// with.
const CPUID_CLFLUSH: u32 = 1 << 19;

/// The invalidation wait descriptor's type (VT-d §6.5.2.8), which `firmware_queue` reads from the
/// last descriptor of firmware's queue.
const WAIT_DESCRIPTOR: u64 = 0x5;

/// hv's VT-d units, translating with the root identity domain.
pub type Vtd = Iommu<Mmio, VtdMem, PoolFrames>;

/// What hv takes from the DMAR, copied out of the table, which hv's page tables don't map. hv-mm
/// decides which frames the RMRRs and the units' registers touch, and refuses the records that
/// make no sense (`FrameTable::from_platform`).
pub struct Dmar {
    /// The Host Address Width field: the platform's DMA address width, in bits, minus one.
    pub haw: u8,
    /// The remapping units, which `drhd::check` accepted.
    pub units: Vec<Drhd>,
    /// Each unit's registers: their base and the DRHD's size field.
    pub windows: Vec<Unit>,
    /// The memory that devices keep using for DMA (the RMRRs): each one's first and last byte.
    pub rmrrs: Vec<Rmrr>,
    /// The end of the entry identity map, which reaches the units' registers.
    pub identity_end: u64,
}

/// Reads the units and the RMRRs from `table`, the firmware's DMAR, whose units' registers must
/// lie below `identity_end`, on the entry identity map, where hv brings them up. Without a valid
/// DMAR, hv refuses to start: VT-d is what keeps devices out of its memory. So it does without a
/// unit that catches every device, unless `unsafe_settings` lets it.
pub fn parse(table: Option<&[u8]>, identity_end: u64, unsafe_settings: UnsafeSettings) -> Dmar {
    let without_catch_all = unsafe_settings.flags & UnsafeSettings::VTD_WITHOUT_CATCH_ALL != 0;
    if without_catch_all {
        warning!(
            "hv.toml's unsafe_vtd_without_catch_all is set: a device that no VT-d unit lists \
             can reach any memory, hv's included (development only)"
        );
    }
    let Some(bytes) = table else {
        stop::fatal(|| error!("hv refuses to start: the firmware lists no DMAR"))
    };
    let table = match dmar::Dmar::parse(bytes) {
        Ok(table) => table,
        Err(error) => stop::fatal(|| error!("hv refuses to start: the DMAR: {error:?}")),
    };
    let mut dmar = Dmar {
        haw: table.host_address_width(),
        units: Vec::new(),
        windows: Vec::new(),
        rmrrs: Vec::new(),
        identity_end,
    };
    for structure in table.structures() {
        match structure {
            RemappingStructure::Drhd(unit) => {
                dmar.units.push(Drhd {
                    base: unit.register_base,
                    segment: unit.segment,
                    flags: unit.flags,
                });
                dmar.windows.push(Unit {
                    base: unit.register_base,
                    size: unit.size,
                });
            }
            // The limit is the region's last byte.
            RemappingStructure::Rmrr(region) => dmar.rmrrs.push(Rmrr {
                base: region.base,
                last: region.limit,
            }),
            _ => {}
        }
    }
    if let Err(invalid) = drhd::check(&dmar.units, without_catch_all) {
        stop::fatal(|| error!("hv refuses to start: the DMAR's units: {invalid:?}"));
    }
    if dmar.units.len() > MAX_UNITS {
        stop::fatal(|| error!("hv refuses to start: more than {MAX_UNITS} VT-d units"));
    }
    for window in &dmar.windows {
        // `None` if the registers run past the end of the address space.
        let end = window.frames().map(|frames| frames.start + frames.pages);
        if end.is_none_or(|end| end > identity_end / PAGE_SIZE) {
            stop::fatal(|| {
                error!(
                    "hv refuses to start: the VT-d unit at {:#x} lies beyond the entry identity \
                     map",
                    window.base
                )
            });
        }
    }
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
    dmar
}

/// The mappings of the units' registers in hv's page tables: the frames that each unit's
/// registers touch, at their identity addresses, read-write, never executable, uncached, and
/// global.
pub fn segments(dmar: &Dmar) -> Vec<Segment> {
    // `parse` refused every unit whose registers run past the end of the address space.
    dmar.windows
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

/// The first frame past those that the identity domain over `dmar`'s units maps, the lowest of:
/// - the frame table `table`'s limit;
/// - the first frame past the widest addresses that both the units (the DMAR's host address
///   width) and the domain's 4-level tables translate;
/// - the first frame past the memory that the platform describes: the table's span (the first
///   4 GiB and the memory map's RAM and hv regions) and the RMRRs.
///
/// The domain maps every frame below it except hv's, and no frame past it, so its tables grow with
/// the memory that the platform describes, not with the address width. A device's DMA above that
/// memory, such as peer-to-peer DMA to another device's high BAR, faults.
pub fn bound(dmar: &Dmar, table: &FrameTable) -> u64 {
    let bits = (u64::from(dmar.haw) + 1).min(DOMAIN_BITS);
    // `FrameTable::from_platform` refused every RMRR that touches no frame.
    let described = dmar
        .rmrrs
        .iter()
        .filter_map(Rmrr::frames)
        .map(|frames| frames.start + frames.pages)
        .fold(table.span(), u64::max);
    table
        .frames()
        .min(1 << bits.saturating_sub(12))
        .min(described)
}

/// Brings up every unit that `dmar` describes, translating with the root identity domain over
/// the frames below the domain's bound (`bound`) that `table`, hv's frame table, doesn't give hv.
/// The units' tables and queues come from the boot pool, the frames `pool`, which the units must
/// reach. `regions`, the memory map's, tell hv where it may read firmware's queue if it refuses.
pub fn start(
    dmar: &Dmar,
    table: &FrameTable,
    regions: &[Region],
    pool: hv_boot::info::Frames,
) -> Vtd {
    let haw = u64::from(dmar.haw) + 1;
    if haw < 12 || pool.end > 1 << (haw.min(52) - 12) {
        stop::fatal(|| error!("hv refuses to start: the boot pool lies beyond VT-d's reach"));
    }
    if hv_intrinsics::cpu::cpuid(1, 0).edx & CPUID_CLFLUSH == 0 {
        stop::fatal(|| {
            error!("hv refuses to start: the processor has no CLFLUSH for VT-d's tables")
        });
    }
    // One frame, by its physical address, for the units' status words: unit `i`'s is its `i`-th.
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
    let keep: Vec<Frames> = table
        .runs(Owner::Hv, bound)
        .iter()
        .map(|run| Frames {
            start: run.start,
            end: run.start + run.pages,
        })
        .collect();
    let max_leaf = boot::largest_pages(&units, dmar.haw);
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
        unsafe { boot::start(units, dmar.haw, domain, VtdMem::new(0, true), &keep, bound) };
    match started {
        Ok(iommu) => {
            info!(
                "VT-d: identity domain on every unit ({}), over the frames below {bound:#x} but \
                 hv's {} runs",
                iommu.count(),
                keep.len()
            );
            iommu
        }
        Err(boot::Error::Unit(index, unit::Error::FirmwareQueue { iqa, head, tail })) => {
            stop::fatal(|| firmware_queue(index, iqa, head, tail, dmar.identity_end, regions))
        }
        Err(error) => stop::fatal(|| error!("hv refuses to start: VT-d: {error:?}")),
    }
}

/// Logs why hv refuses to start when VT-d unit `index` keeps firmware's invalidation queue on,
/// from the queue's IQA_REG `iqa`, IQH_REG `head`, and IQT_REG `tail`: the unit hasn't fetched
/// every descriptor, or it keeps the queue on although it has, as QEMU's does unless the last
/// descriptor was a wait. hv then names that descriptor's type, which it reads from the queue on
/// the entry identity map, which ends at `identity_end`, only if the memory map's `regions` list
/// it as memory that a read can't disturb (`plain_memory`); otherwise it logs only the address,
/// since IQA_REG may point anywhere. hv doesn't add a wait of its own to firmware's queue
/// (confirmed by the owner, 2026-12-03; revisited on the test machine).
fn firmware_queue(
    index: usize,
    iqa: u64,
    head: u64,
    tail: u64,
    identity_end: u64,
    regions: &[Region],
) {
    if head != tail {
        error!(
            "hv refuses to start: VT-d unit {index} keeps firmware's invalidation queue on; it \
             hasn't fetched the descriptors from {head:#x} up to {tail:#x}"
        );
        return;
    }
    // IQA_REG's DW (bit 11) sets 256-bit descriptors, and its QS (bits 2:0) a queue of 2^QS
    // pages; IQH_REG holds the next descriptor's byte offset (VT-d §11.4.9).
    let width = 16 << ((iqa >> 11) & 1);
    let size = PAGE_SIZE << (iqa & 7);
    let offset = ((head & (size - 1) & !(width - 1)) + size - width) % size;
    let last = (iqa & !0xfff).wrapping_add(offset);
    if last.checked_add(8).is_none_or(|end| end > identity_end) || !plain_memory(regions, last, 8) {
        error!(
            "hv refuses to start: VT-d unit {index} keeps firmware's invalidation queue on; its \
             last descriptor, at {last:#x}, isn't in RAM that the entry identity map reaches"
        );
        return;
    }
    // SAFETY: the entry identity map reaches the descriptor, in memory that the memory map lists
    // as RAM, so the read has no side effect, and the unit fetched the descriptor already.
    let lo = unsafe { core::ptr::read_volatile(last as *const u64) };
    let kind = (lo & 0xf) | (((lo >> 9) & 7) << 4);
    if kind == WAIT_DESCRIPTOR {
        error!(
            "hv refuses to start: VT-d unit {index} keeps firmware's invalidation queue on, \
             although its last descriptor, at {last:#x}, is a wait ({WAIT_DESCRIPTOR:#x})"
        );
    } else {
        error!(
            "hv refuses to start: VT-d unit {index} keeps firmware's invalidation queue on; its \
             last descriptor, at {last:#x}, has type {kind:#x}, not a wait ({WAIT_DESCRIPTOR:#x})"
        );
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
            && matches!(
                region.kind,
                Kind::Ram
                    | Kind::Hv
                    | Kind::Firmware(
                        FirmwareKind::AcpiReclaim
                            | FirmwareKind::AcpiNvs
                            | FirmwareKind::Persistent
                            | FirmwareKind::SoftReserved
                    )
            )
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
