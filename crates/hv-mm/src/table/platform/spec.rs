// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_boot::info::{Frames, Layout};
use hv_boot::map::Kind;
use hv_spec::prim::Frame;
use hv_spec::state::FrameState;
use vstd::prelude::*;

use super::*;
use crate::table::build::spec::booted;
use crate::table::dmar::spec::{rmrr_ranges, unit_ranges};

verus! {

/// The width of the processor's physical addresses, in bits, that CPUID 80000008H:EAX gives in
/// its bits 7:0, taken as at least 32 and at most 52, x86-64's most.
pub open spec fn address_bits(address_sizes: u32) -> u64 {
    let bits = (address_sizes & 0xff) as u64;
    if bits < 32 {
        32
    } else if bits > 52 {
        52
    } else {
        bits
    }
}

/// The frames that the processor's physical addresses reach.
pub open spec fn frame_limit(address_sizes: u32) -> u64 {
    1u64 << ((address_bits(address_sizes) - 12) as u64)
}

/// The kind, in the table, of memory that hv-boot classifies as `kind`: RAM is the root's, hv's
/// memory is hv's, and the memory that the firmware keeps is reserved.
pub open spec fn region_kind(kind: Kind) -> RegionKind {
    match kind {
        Kind::Ram => RegionKind::Ram,
        Kind::Hv => RegionKind::Hv,
        Kind::Firmware(_) => RegionKind::Reserved,
    }
}

/// hv-boot's `region` as the table's.
pub open spec fn table_region(region: hv_boot::regions::Region) -> Region {
    Region { start: region.start, pages: region.pages, kind: region_kind(region.kind) }
}

/// hv-boot's `regions` as the table's.
pub open spec fn table_regions(regions: Seq<hv_boot::regions::Region>) -> Seq<Region> {
    regions.map_values(|region: hv_boot::regions::Region| table_region(region))
}

/// `frames` as a range of the table's.
pub open spec fn range(frames: Frames) -> Range {
    Range { start: frames.start, pages: (frames.end - frames.start) as u64 }
}

/// The nonempty ones among `frames`, in order, as the table's ranges.
pub open spec fn nonempty(frames: Seq<Frames>) -> Seq<Range>
    decreases frames.len(),
{
    if frames.len() == 0 {
        Seq::empty()
    } else {
        let rest = nonempty(frames.drop_last());
        if frames.last().start < frames.last().end {
            rest.push(range(frames.last()))
        } else {
            rest
        }
    }
}

/// The table that hv boots with on the platform that the memory map's `regions`, the layout of
/// hv's memory, CPUID 80000008H:EAX, and the DMAR's `rmrrs` and `units` describe.
pub open spec fn platform(
    regions: Seq<hv_boot::regions::Region>,
    layout: Layout,
    address_sizes: u32,
    rmrrs: Seq<Rmrr>,
    units: Seq<Unit>,
) -> Map<Frame, FrameState> {
    booted(
        table_regions(regions),
        frame_limit(address_sizes) as nat,
        nonempty(layout.hv()),
        rmrr_ranges(rmrrs),
        unit_ranges(units),
    )
}

} // verus!
