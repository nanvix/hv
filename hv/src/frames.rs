// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's frame table at boot (docs/architecture/memory.md): the memory map's regions, with hv's
//! memory carved out of the root's RAM, the memory that devices keep using for DMA reserved, and
//! the VT-d units' registers made hv's.

use alloc::vec::Vec;

use hv_abi::boot::PAGE_SIZE;
use hv_boot::info::{Frames, Layout};
use hv_boot::map::Kind;
use hv_boot::regions::Region;
use hv_mm::region::{self, RegionKind};
use hv_mm::table::build::Range;
use hv_mm::table::{FrameTable, Owner};

use crate::log::{error, info};
use crate::{stop, validation, vtd};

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

/// The frames that the `size` bytes at `base` touch. The DMAR's ranges, which this takes, are
/// nonempty, and they don't pass the end of the address space.
fn touched(base: u64, size: u64) -> Range {
    let start = base / PAGE_SIZE;
    Range {
        start,
        pages: (base + size).div_ceil(PAGE_SIZE) - start,
    }
}
