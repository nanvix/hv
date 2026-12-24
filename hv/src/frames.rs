// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's frame table at boot (docs/architecture/memory.md): the memory map's regions, with hv's
//! memory carved out of the root's RAM, the memory that devices keep using for DMA reserved, and
//! the MMIO that hv keeps, such as the IOMMUs' registers, made hv's. hv-mm's verified
//! `platform::needed` and `FrameTable::from_platform` decide all of it: the glue only hands them
//! what boot read.
//!
//! Once the boot steps that read the table are done with it, it moves into run time's frames,
//! with the pool that the root deposits frames into for hv's metadata, which the partition table
//! takes over.

use hv_abi::boot::PAGE_SIZE;
use hv_boot::info::Layout;
use hv_boot::regions::Region;
use hv_intrinsics::{cpu, msr};
use hv_mm::frames::{self, PoolSize};
use hv_mm::table::build::Range;
use hv_mm::table::iommu::{Reserved, Unit};
use hv_mm::table::{FrameTable, Owner, platform};
use hv_paging::hv::DIRECT_BASE;
use hv_paging::mem::DirectMem;

use crate::log::{error, info};
use crate::{memory, root, stop, validation};

/// CPUID.01H:EDX\[19\]: the processor has `clflush`.
const CPUID_CLFSH: u32 = 1 << 19;

/// Fills the frame of all ones: the frame that the root reads at the ECAM pages of the PCI
/// functions that hv hides (docs/architecture/boot.md, "AMD-Vi first"), the boot pool's last frame,
/// which the heap never hands out and the tables' reserves leave out (`memory::ones_frame`). hv
/// fills it with 0xFF, and writes its lines back from the caches between two fences, once the frame
/// table has reserved it and before any table maps it, so that the root's UC aliases of it read all
/// ones even where the CPUs don't snoop their own caches. Nothing writes it again. Stops hv if the
/// processor has no `clflush`.
pub fn ones() {
    let leaf = cpu::cpuid(1, 0);
    let line = u64::from((leaf.ebx >> 8) & 0xff) * 8;
    if leaf.edx & CPUID_CLFSH == 0 || line == 0 {
        stop::fatal(|| error!("hv refuses to start: the frame of all ones needs `clflush`"));
    }
    let frame = memory::ones_frame();
    let pa = frame * PAGE_SIZE;
    let base = memory::virt(pa);
    // SAFETY: the frame is hv's for good, the boot pool's last, which `virt` maps, and which
    // nothing else uses: the heap never hands it out.
    unsafe { core::ptr::write_bytes(base, 0xff, PAGE_SIZE as usize) };
    // MFENCE: on AMD's processors without CLFLUSHOPT, CLFLUSH can take effect while older stores
    // still wait in the store buffer, which would cache the line again after the flush (APM Vol. 3,
    // CLFLUSH). Not `fence(SeqCst)`: its locked instruction doesn't order CLFLUSH there.
    msr::fence();
    for offset in (0..PAGE_SIZE).step_by(line as usize) {
        // SAFETY: the offset lies within the frame, which `virt` maps, and CPUID reports
        // `clflush`.
        unsafe { cpu::clflush(base as u64 + offset) };
    }
    // MFENCE: the lines are in memory before anything maps the frame.
    msr::fence();
    info!("frame of all ones: {pa:#x}");
}

/// Builds hv's frame table from the memory map's `regions`, with the ranges that validation found
/// in `layout`, the memory that the IOMMUs' tables reserve, `reserved` (the DMAR's RMRRs, or the
/// IVRS's IVMD ranges), the MMIO that hv keeps, `units` (the IOMMUs' registers, the chipset's
/// windows, and the hidden functions' ECAM pages), and with the frame of all ones `ones`, if any,
/// reserved, or stops hv with the range or the record at fault.
pub fn table(
    regions: &[Region],
    layout: &Layout,
    reserved: &[Reserved],
    units: &[Unit],
    ones: Option<u64>,
) -> FrameTable {
    // The table covers the frames below MAXPHYADDR (CPUID 80000008H:EAX[7:0]) that the root's
    // identity tables can reach, its EPT (`root::ept_width`) or under SVM its NPT
    // (`root::npt_width`), and no more: the tables cover every frame that the root may reach
    // (`hv_partition`'s `root_identity`). So the table ends below the addresses that TME-MK's key
    // IDs make, at which hv's frames would pass for MMIO.
    let cpuid = validation::address_sizes();
    let bits = cpuid & 0xff;
    let address_sizes = match root::ept_width().or_else(root::npt_width) {
        Some(width) if width < bits => {
            info!(
                "frame table: the root's page tables map {width} of the CPU's {bits} address bits"
            );
            (cpuid & !0xff) | width
        }
        _ => cpuid,
    };
    let limit = platform::frame_limit(address_sizes);
    let (regions, spare) = regions.split_at(platform::needed(regions, limit));
    let range = |region: &Region| Range {
        start: region.start,
        pages: region.pages,
    };
    for region in spare {
        let (range, kind) = (range(region), region.kind);
        info!("frame table: left out {range} ({kind:?}), which reaches past its end");
    }
    match FrameTable::from_platform(regions, layout, address_sizes, reserved, units, ones) {
        Ok(table) => {
            info!(
                "frame table: {:#x} frames, {:#x} of them hv's",
                table.frames(),
                table.count(Owner::Hv, table.frames())
            );
            table
        }
        Err(refusal) => stop::fatal(|| {
            if let Some(last) = regions.last().filter(|r| r.start + r.pages > limit) {
                let (range, kind) = (range(last), last.kind);
                error!("frame table: memory at {range} ({kind:?}) reaches past its end");
            }
            error!("hv refuses to start: {refusal}")
        }),
    }
}

/// Starts run time's frames with the boot `table`, and a deposit pool that holds at most
/// `deposit_limit` bytes of the root's RAM, or a 64th of it if that is 0, and returns them for the
/// partition table, whose lock then serializes every change to them. Stops hv if the pool's free
/// list doesn't fit in what is left of the boot pool.
pub fn start(table: FrameTable, deposit_limit: u64) -> frames::Frames {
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
    frames::Frames::new(table, capacity as usize, direct)
}
