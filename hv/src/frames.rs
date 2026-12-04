// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's frame table at boot (docs/architecture/memory.md): the memory map's regions, with hv's
//! memory carved out of the root's RAM, the memory that devices keep using for DMA reserved, and
//! the VT-d units' registers made hv's.
//!
//! Once the boot steps that read the table are done with it, it moves into run time's frames,
//! with the pool that the root deposits frames into for hv's metadata.

use alloc::vec::Vec;

use hv_abi::boot::PAGE_SIZE;
use hv_boot::info::{Frames, Layout};
use hv_boot::map::Kind;
use hv_boot::regions::Region;
use hv_mm::frames;
use hv_mm::region::{self, RegionKind};
use hv_mm::table::build::Range;
use hv_mm::table::{FrameTable, Owner};
use hv_paging::hv::DIRECT_BASE;
use hv_paging::mem::DirectMem;
use hv_smp::lock::{TicketLock, Unconstrained};

use crate::log::{error, info};
use crate::{memory, stop, validation, vtd};

/// By default, the pool can hold a 64th of the root's RAM (`HvMemory::deposit_limit`).
const DEFAULT_SHARE: u64 = 64;

/// Run time's frames: the frame table and the deposit pool, which [`start`] builds. They're handed
/// over once, to the partition manager, whose lock then serializes every change to them.
static FRAMES: TicketLock<Option<frames::Frames>, Unconstrained> = TicketLock::new(None);

/// Builds hv's frame table from the memory map's `regions`, with the ranges that validation found
/// in `layout` and what `dmar` describes, or stops hv with the range at fault.
pub fn table(regions: &[Region], layout: &Layout, dmar: &vtd::Dmar) -> FrameTable {
    let regions: Vec<region::Region> = regions
        .iter()
        .map(|region| region::Region {
            start: region.start,
            pages: region.pages,
            kind: match region.kind {
                Kind::Ram => RegionKind::Ram,
                // No region is hv's: `hv_boot::map::kind` makes each descriptor RAM or firmware
                // memory, and hv's ranges come below, from validation. One would stay hv's.
                Kind::Hv => RegionKind::Hv,
                Kind::Firmware(_) => RegionKind::Reserved,
            },
        })
        .collect();
    // What hv keeps for good: its own memory, and what hvloader handed over with it. An absent
    // persistent log region has no frames.
    let hv: Vec<Range> = [
        layout.image,
        layout.pool,
        layout.trampoline,
        layout.persistent_log,
        layout.page_tables,
        layout.stack,
        layout.boot_info,
        layout.memory_map,
    ]
    .into_iter()
    .filter(|frames| frames.start < frames.end)
    .map(|frames: Frames| Range {
        start: frames.start,
        pages: frames.end - frames.start,
    })
    .collect();
    // The memory map's ACPI regions are already reserved: they're firmware memory.
    let firmware: Vec<Range> = dmar
        .reserved
        .iter()
        .map(|&(base, size)| touched(base, size))
        .collect();
    let kept: Vec<Range> = dmar
        .windows
        .iter()
        .map(|&(base, size)| touched(base, size))
        .collect();
    let limit = validation::frame_limit();
    match FrameTable::boot(&regions, limit, &hv, &firmware, &kept) {
        Ok(table) => {
            info!(
                "frame table: {:#x} frames, {:#x} of them hv's",
                table.frames(),
                table.count(Owner::Hv, table.frames())
            );
            table
        }
        Err(refusal) => stop::fatal(|| error!("hv refuses to start: {refusal}")),
    }
}

/// Starts run time's frames with the boot `table`, and a deposit pool that holds at most
/// `deposit_limit` bytes of the root's RAM, or a 64th of it if that is 0. Stops hv if the pool's
/// free list doesn't fit in what is left of the boot pool.
pub fn start(table: FrameTable, deposit_limit: u64) {
    let root = table.count(Owner::Root, table.frames());
    let capacity = match deposit_limit {
        0 => root / DEFAULT_SHARE,
        limit => (limit / PAGE_SIZE).min(root),
    };
    // The free list holds a frame number for each frame of capacity, after the padding that
    // aligning it may take.
    let needed = capacity * size_of::<u64>() as u64 + align_of::<u64>() as u64 - 1;
    let available = memory::available();
    if needed > available {
        stop::fatal(|| {
            error!(
                "hv refuses to start: a deposit pool of {capacity:#x} frames needs {} KiB of the \
                 boot pool, which has {} KiB left: lower hv.deposit_mib, or raise hv.reserve_mib",
                needed.div_ceil(1024),
                available / 1024
            )
        });
    }
    info!("deposit pool: up to {capacity:#x} of the root's {root:#x} frames");
    // SAFETY: the pool adopts a frame only to zero it, when it frees the frame or hands it back to
    // the root, which happens in hypercalls, once every CPU runs on hv's tables. Their direct map
    // maps all RAM but hv's image read-write at DIRECT_BASE plus its address, and nothing else
    // uses a frame that the pool frees or hands back. `new` adopts nothing. The offset isn't
    // `memory::virt(0)`, which is still the entry identity map's here, before `paging::enter`.
    let direct = unsafe { DirectMem::new(DIRECT_BASE) };
    let mut guard = FRAMES.lock();
    *guard.get_mut() = Some(frames::Frames::new(table, capacity as usize, direct));
    guard.unlock();
}

/// The frames that the `size` bytes at `base` touch. The DMAR's ranges, which this takes, are
/// nonempty, and they don't pass the end of the address space.
fn touched(base: u64, size: u64) -> Range {
    let start = base / PAGE_SIZE;
    Range {
        start,
        pages: (base + size).div_ceil(PAGE_SIZE) - start,
    }
}
