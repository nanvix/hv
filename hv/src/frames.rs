// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's frame table at boot (docs/architecture/memory.md): the memory map's regions, with hv's
//! memory carved out of the root's RAM, the memory that devices keep using for DMA reserved, and
//! the VT-d units' registers made hv's. hv-mm's verified `FrameTable::from_platform` decides all
//! of it: the glue only hands it what boot read.
//!
//! Once the boot steps that read the table are done with it, it moves into run time's frames,
//! with the pool that the root deposits frames into for hv's metadata.

use hv_boot::info::Layout;
use hv_boot::regions::Region;
use hv_mm::frames::{self, PoolSize};
use hv_mm::table::{FrameTable, Owner};
use hv_paging::hv::DIRECT_BASE;
use hv_paging::mem::DirectMem;
use hv_smp::lock::{TicketLock, Unconstrained};

use crate::log::{error, info};
use crate::{memory, root, stop, validation, vtd};

/// Run time's frames: the frame table and the deposit pool, which [`start`] builds. They're handed
/// over once, to the partition manager, whose lock then serializes every change to them.
static FRAMES: TicketLock<Option<frames::Frames>, Unconstrained> = TicketLock::new(None);

/// Builds hv's frame table from the memory map's `regions`, with the ranges that validation found
/// in `layout` and what `dmar` describes, or stops hv with the range or the record at fault.
pub fn table(regions: &[Region], layout: &Layout, dmar: &vtd::Dmar) -> FrameTable {
    // The table covers the frames below MAXPHYADDR (CPUID 80000008H:EAX[7:0]) that the root's EPT
    // can reach, and no more (`root::ept_width`): the root's identity maps cover every frame that
    // the root may reach (`hv_partition`'s `root_identity`).
    let cpuid = validation::address_sizes();
    let address_sizes = match root::ept_width() {
        Some(width) => (cpuid & !0xff) | (cpuid & 0xff).min(width),
        None => cpuid,
    };
    match FrameTable::from_platform(regions, layout, address_sizes, &dmar.rmrrs, &dmar.windows) {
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
    let PoolSize {
        capacity,
        bytes: needed,
    } = frames::pool_size(root, deposit_limit);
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
