// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's own page tables (docs/architecture/memory.md): the layout that hv describes to
//! hv-paging's verified builder, and the switch from the entry page tables to them, with the
//! protections that their entries assume.
//!
//! The tables map hv's image at its link addresses, each part with its own rights, except a guard
//! page below the boot stack; the boot pool, which holds the heap and the tables themselves, the
//! persistent log region, and the GOP framebuffer at their identity addresses, so that the pointers
//! that hv made on the entry tables stay valid; the segments that other boot steps add, such as
//! the VT-d units' registers; and, in the direct map, RAM and the ACPI tables, except hv's image,
//! whose code nothing may write.

use alloc::vec;
use alloc::vec::Vec;

use hv_abi::boot::{BootInfo, PAGE_SIZE};
use hv_boot::info::{Frames, Layout};
use hv_boot::map::{FirmwareKind, Kind};
use hv_boot::regions::Region;
use hv_intrinsics::{cpu, cr, msr};
use hv_paging::hv::{self, Access, Cache, Caps, Range, Segment};
use hv_paging::mem::{Bump, DirectMem};

use crate::log::{error, info};
use crate::{memory, stop};

const IA32_PAT: u32 = 0x277;
const IA32_EFER: u32 = 0xc000_0080;
const EFER_NXE: u64 = 1 << 11;
const CR0_WP: u64 = 1 << 16;
const CR4_PGE: u64 = 1 << 7;
const CR4_SMEP: u64 = 1 << 20;
const CR4_SMAP: u64 = 1 << 21;

unsafe extern "C" {
    /// The bounds of hv's image and of its parts, from the linker script.
    static __hv_start: u8;
    static __rodata_start: u8;
    static __data_start: u8;
    static __stack_guard: u8;
    static __boot_stack: u8;
    static __hv_end: u8;
}

/// Builds hv's page tables for `boot`, whose ranges validation located in `layout` and whose
/// memory map's regions are `regions`, with the `extra` segments that other boot steps map, such
/// as the CPUs' stacks and VT-d's registers, and
/// returns the physical address of their root. Their frames come from the boot pool. Stops hv if
/// the tables can't be built.
pub fn build(boot: &BootInfo, layout: &Layout, regions: &[Region], extra: &[Segment]) -> u64 {
    let caps = caps();
    let mut segments = segments(boot, layout);
    segments.extend_from_slice(extra);
    let direct = direct(regions, layout.image);
    let tables = hv::Layout {
        segments: &segments,
        direct: &direct,
    };
    let Some(frames) = hv::frames_needed(&tables, caps) else {
        stop::fatal(|| error!("hv's page tables can't map its address space"))
    };
    let Some(start) = memory::alloc_frames(frames) else {
        stop::fatal(|| error!("the boot pool can't spare {frames} frames for hv's page tables"))
    };
    let Some(mut alloc) = Bump::new(start, frames) else {
        stop::fatal(|| error!("hv's page tables can't start at {start:#x}"))
    };
    // SAFETY: the frames come from the boot pool, which only hv uses, and which both the entry
    // tables and hv's own map at its identity addresses: offset 0, before and after the switch.
    let mem = unsafe { DirectMem::new(0) };
    match hv::build(&tables, caps, mem, &mut alloc) {
        Ok(table) => {
            info!("page tables: {frames} frames from {start:#x}");
            table.root()
        }
        Err(reason) => stop::fatal(|| error!("hv's page tables: {reason:?}")),
    }
}

/// Makes the processor that calls it run on hv's page tables, whose root is at `root`, with the
/// protections that their entries assume: hv's PAT, whose entries 0 and 3, the only ones that hv's
/// entries use, hold their power-up memory types, no execution where an entry says so
/// (EFER.NXE), no supervisor writes to read-only pages (CR0.WP), no supervisor access to user
/// pages (SMEP and SMAP, where the processor has them), and global translations (CR4.PGE).
pub fn enter(root: u64) {
    let features = cpu::cpuid(7, 0).ebx;
    let mut protections = CR4_PGE;
    if features & (1 << 7) != 0 {
        protections |= CR4_SMEP;
    }
    if features & (1 << 20) != 0 {
        protections |= CR4_SMAP;
    }
    let cr4 = cr::read_cr4();
    // SAFETY: the tables at `root` map exactly what `build` described (hv-paging's proofs): hv's
    // image at its link addresses, which holds the code that runs here, its stacks, and its
    // descriptor tables; the pool, which holds every heap block, at its identity addresses; and
    // nothing hv uses at a user address. Clearing CR4.PGE first drops every cached translation of
    // the entry tables, global ones included. The PAT value and EFER.NXE are what the entries'
    // memory types and no-execute bits assume, hv never writes to its read-only pages, and it has
    // no user pages, which SMEP and SMAP would guard. The entry tables map all memory and the
    // framebuffer through PAT entry 0, and so do hv's, which this PAT makes write-back: the MTRRs
    // decide their types on both. What else hv maps, the IOMMU's register windows, stays
    // uncacheable, as the MTRRs make device memory on the entry tables, and past the memory the
    // pages themselves too. So a page that may hold dirty cache lines (write-back) stays
    // write-back, and no cache needs flushing (SDM Vol. 3A §14.12.4).
    // Entries 4 and 5, which this PAT makes WC and WP for NPT's leaves, map nothing of either.
    unsafe {
        cr::write_cr4(cr4 & !CR4_PGE);
        msr::write(IA32_PAT, hv::PAT);
        msr::write(IA32_EFER, msr::read(IA32_EFER) | EFER_NXE);
        cr::write_cr3(root);
        cr::write_cr0(cr::read_cr0() | CR0_WP);
        cr::write_cr4(cr4 | protections);
    }
    memory::use_direct_map();
}

/// What the processor's paging supports.
fn caps() -> Caps {
    Caps {
        page_1g: cpu::cpuid(0x8000_0001, 0).edx & (1 << 26) != 0,
        maxphyaddr: u64::from(cpu::cpuid(0x8000_0008, 0).eax & 0xff),
    }
}

/// hv's image, by parts, at its link addresses, with the page below the boot stack left unmapped;
/// the pool, the persistent log region, and the framebuffer, at their identity addresses.
fn segments(boot: &BootInfo, layout: &Layout) -> Vec<Segment> {
    let (start, rodata, data, guard, stack, end) = (
        &raw const __hv_start as u64,
        &raw const __rodata_start as u64,
        &raw const __data_start as u64,
        &raw const __stack_guard as u64,
        &raw const __boot_stack as u64,
        &raw const __hv_end as u64,
    );
    let image = |from: u64, to: u64, access| Segment {
        virt: from,
        phys: boot.hv.image.base + (from - start),
        pages: (to - from) / PAGE_SIZE,
        access,
        cache: Cache::WriteBack,
        global: true,
    };
    let mut segments = vec![
        image(start, rodata, Access::ReadExecute),
        image(rodata, data, Access::Read),
        image(data, guard, Access::ReadWrite),
        image(stack, end, Access::ReadWrite),
    ];
    segments.push(identity(layout.pool));
    // The log reaches the persistent log region through `memory::virt`, whose identity address
    // must stay valid until the switch to these tables makes `virt` use the direct map.
    if layout.persistent_log.start != layout.persistent_log.end {
        segments.push(identity(layout.persistent_log));
    }
    let fb = boot.framebuffer.memory;
    if fb.size != 0 {
        let first = fb.base / PAGE_SIZE;
        let last = (fb.base + fb.size).div_ceil(PAGE_SIZE);
        let frames = Frames {
            start: first,
            end: last,
        };
        // Through PAT entry 0, as on the entry tables, the framebuffer keeps the memory type that
        // the MTRRs give it: the one that the firmware and the GOP console have used so far.
        segments.push(identity(frames));
    }
    segments
}

/// The read-write, never executable mapping of `frames` at their identity addresses, through PAT
/// entry 0, as the entry tables map all memory and the framebuffer.
fn identity(frames: Frames) -> Segment {
    Segment {
        virt: frames.start * PAGE_SIZE,
        phys: frames.start * PAGE_SIZE,
        pages: frames.end - frames.start,
        access: Access::ReadWrite,
        cache: Cache::WriteBack,
        global: true,
    }
}

/// The direct map's ranges, sorted by address: RAM and the ACPI tables among `regions`, which are
/// sorted, write-back, except hv's `image`.
fn direct(regions: &[Region], image: Frames) -> Vec<Range> {
    let mut ranges = Vec::new();
    let mut add = |start: u64, end: u64| {
        if start < end {
            ranges.push(Range {
                phys: start * PAGE_SIZE,
                pages: end - start,
                cache: Cache::WriteBack,
            });
        }
    };
    for region in regions {
        if let Kind::Ram | Kind::Firmware(FirmwareKind::AcpiReclaim | FirmwareKind::AcpiNvs) =
            region.kind
        {
            let end = region.start + region.pages;
            add(region.start, end.min(image.start));
            add(region.start.max(image.end), end);
        }
    }
    ranges
}
