// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_boot::info::{Frames, Layout};
use hv_boot::map::Kind;
use hv_spec::prim::Frame;
use hv_spec::state::FrameState;
use vstd::prelude::*;

use super::*;
use crate::table::build::spec::booted;
use crate::table::iommu::spec::{reserved_ranges, unit_ranges};
use crate::table::spec::with_range;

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

/// `region` reaches past frame `limit`, and holds no memory.
pub open spec fn spare(region: hv_boot::regions::Region, limit: u64) -> bool {
    region.start + region.pages > limit && !hv_boot::map::spec::holds_memory(region.kind)
}

/// `regions` are sorted by address, and no two of them share a frame.
pub open spec fn apart(regions: Seq<hv_boot::regions::Region>) -> bool {
    forall|i: int, j: int|
        #![trigger regions[i], regions[j]]
        0 <= i < j < regions.len() ==> regions[i].start + regions[i].pages <= regions[j].start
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
/// hv's memory, CPUID 80000008H:EAX, and the IOMMU's `reserved` memory and `units` describe, with
/// the frame of all ones, `ones`, reserved if hv hides PCI functions.
pub open spec fn platform(
    regions: Seq<hv_boot::regions::Region>,
    layout: Layout,
    address_sizes: u32,
    reserved: Seq<Reserved>,
    units: Seq<Unit>,
    ones: Option<u64>,
) -> Map<Frame, FrameState> {
    lent(
        booted(
            table_regions(regions),
            frame_limit(address_sizes) as nat,
            nonempty(layout.hv()),
            reserved_ranges(reserved),
            unit_ranges(units),
        ),
        ones,
    )
}

/// `m` with frame `ones`, if any, reserved.
pub open spec fn lent(m: Map<Frame, FrameState>, ones: Option<u64>) -> Map<Frame, FrameState> {
    match ones {
        Some(f) => with_range(m, f as nat, (f + 1) as nat, FrameState::Reserved),
        None => m,
    }
}

/// Frame `f` is `ones`.
pub open spec fn is_ones(ones: Option<u64>, f: nat) -> bool {
    ones matches Some(o) && o as nat == f
}

/// Every frame of `frames` but `ones` is in `m`, and hv's.
pub open spec fn hv_frames(
    m: Map<Frame, FrameState>,
    frames: Seq<Frames>,
    ones: Option<u64>,
) -> bool {
    forall|i: int, f: nat|
        #![trigger frames[i], m[f]]
        0 <= i < frames.len() && frames[i].contains(f) && !is_ones(ones, f) ==> m.contains_key(f)
            && m[f] is Hv
}

/// One of `regions` holds frame `f`, and it's RAM.
pub open spec fn ram(regions: Seq<hv_boot::regions::Region>, f: nat) -> bool {
    exists|j: int|
        #![trigger regions[j]]
        0 <= j < regions.len() && regions[j].start <= f < regions[j].end() && regions[j].kind
            == Kind::Ram
}

/// A frame of `m` is the root's only if `regions` lists it as RAM.
pub open spec fn root_ram(
    m: Map<Frame, FrameState>,
    regions: Seq<hv_boot::regions::Region>,
) -> bool {
    forall|f: Frame| m.contains_key(f) && (#[trigger] m[f]) is Root ==> ram(regions, f)
}

} // verus!
