// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's frame table at boot (docs/architecture/memory.md): the memory map's regions, with hv's
//! memory carved out of the root's RAM, the memory that devices keep using for DMA reserved, and
//! the VT-d units' registers made hv's. hv-mm's verified `FrameTable::from_platform` decides all
//! of it: the glue only hands it what boot read.

use hv_boot::info::Layout;
use hv_boot::regions::Region;
use hv_mm::table::{FrameTable, Owner};

use crate::log::{error, info};
use crate::{stop, validation, vtd};

/// Builds hv's frame table from the memory map's `regions`, with the ranges that validation found
/// in `layout` and what `dmar` describes, or stops hv with the range or the record at fault.
pub fn table(regions: &[Region], layout: &Layout, dmar: &vtd::Dmar) -> FrameTable {
    let address_sizes = validation::address_sizes();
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
