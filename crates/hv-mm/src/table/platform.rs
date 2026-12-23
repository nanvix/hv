// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The table that hv boots with, from the platform's description (§4.2): the memory map's
//! regions, as hv-boot sorts them; the layout of hv's memory, as hv-boot validates it from
//! BootInfo; the processor's physical-address width; and the IOMMU's records. hv's glue only
//! reads these out of the firmware's structures and CPUID: which frames are hv's, the root's, or
//! reserved is decided here. The table holds only hv's, root, and reserved frames, as hv-spec's
//! initial states do (`frames::refinement::lemma_initial`).

use alloc::vec::Vec;

use hv_boot::info::Layout;
use hv_boot::map::{Kind, holds_memory};

#[cfg(verus_only)]
use super::build::LOW_FRAMES;
use super::build::{Range, Refusal};
use super::iommu::{Reserved, Unit};
use super::*;
use crate::region::{Region, RegionKind};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The frames that the processor's physical addresses reach, from CPUID 80000008H:EAX, whose
/// bits 7:0 give their width: taken as at least 32 bits, and at most 52, x86-64's most.
pub fn frame_limit(address_sizes: u32) -> (limit: u64)
    ensures
        limit == spec::frame_limit(address_sizes),
        LOW_FRAMES <= limit <= hv_boot::info::MAX_FRAMES,
{
    proof {
        proofs::lemma_frame_limit(address_sizes);
    }
    let bits = ((address_sizes & 0xff) as u64).clamp(32, 52);
    1u64 << (bits - 12)
}

/// How many of the memory map's `regions` a table that ends at frame `limit` needs: all but the
/// last ones that reach past its end and hold no memory ([`spec::spare`]), such as a PCI host
/// bridge's MMIO. A sorted map describes the same table without them, since the table has every
/// frame that no region covers as reserved. Memory past the end stays, and
/// [`FrameTable::from_platform`] refuses it: RAM there would be lost to the root without a word, and
/// the root's kernel would find memory of the other kinds in its own memory map, where it couldn't
/// reach it.
pub fn needed(regions: &[hv_boot::regions::Region], limit: u64) -> (n: usize)
    ensures
        n <= regions@.len(),
        forall|i: int| n <= i < regions@.len() ==> spec::spare(#[trigger] regions@[i], limit),
        n > 0 ==> !spec::spare(regions@[n - 1], limit),
        spec::apart(regions@) ==> build::spec::initial(
            spec::table_regions(regions@.take(n as int)),
            limit as nat,
        ) == build::spec::initial(spec::table_regions(regions@), limit as nat),
{
    let mut n = regions.len();
    while n > 0
        invariant
            n <= regions@.len(),
            forall|i: int| n <= i < regions@.len() ==> spec::spare(#[trigger] regions@[i], limit),
        decreases n,
    {
        let region = regions[n - 1];
        let past = region.start > limit || region.pages > limit - region.start;
        if !past || holds_memory(region.kind) {
            proof {
                proofs::lemma_needed(regions@, n as int, limit);
            }
            return n;
        }
        n -= 1;
    }
    proof {
        proofs::lemma_needed(regions@, 0, limit);
    }
    0
}

impl FrameTable {
    /// Builds the table that hv boots with (§4.2) from the platform's description: the memory
    /// map's `regions`, as hv-boot sorts them, over the frames that the processor's physical
    /// addresses reach ([`frame_limit`] of CPUID 80000008H:EAX, `address_sizes`); with hv's
    /// ranges in `layout` (`Layout::hv`: its own memory, and the memory that hvloader hands over
    /// with it) made hv's for good; and with the IOMMU's `reserved` memory reserved and its `units`
    /// made hv's, as [`FrameTable::boot_iommu`] does. Where hv hides PCI functions from the root,
    /// `ones` is the frame of all ones that the root reads at their configuration pages: a frame
    /// of hv's boot pool, outside the units, which the table reserves. The caller takes it from
    /// the boot pool's allocator first, which the table doesn't see, so that nothing else of hv's
    /// gets it. hv refuses to start on an error.
    ///
    /// So only hv's frames are out of the root's reach: hv's ranges but `ones` and the units'
    /// registers are hv's (T2), the reserved memory and `ones` are reserved, which the root and
    /// its devices may reach (T3), and a frame is the root's only if the memory map lists it as
    /// RAM. T3 is only a bound: by design, the root reads `ones` only at the hidden functions'
    /// configuration pages, read-only, and no device reaches it (docs/architecture/boot.md).
    pub fn from_platform(
        regions: &[hv_boot::regions::Region],
        layout: &Layout,
        address_sizes: u32,
        reserved: &[Reserved],
        units: &[Unit],
        ones: Option<u64>,
    ) -> (result: Result<FrameTable, Refusal>)
        ensures
            match result {
                Ok(table) => {
                    &&& table.wf()
                    &&& table.spec_frames() == spec::frame_limit(address_sizes)
                    &&& build::spec::booting(table@)
                    &&& table@ == spec::platform(
                        regions@,
                        *layout,
                        address_sizes,
                        reserved@,
                        units@,
                        ones,
                    )
                    &&& spec::hv_frames(table@, layout.hv(), ones)
                    &&& build::spec::hv_ranges(
                        table@,
                        iommu::spec::unit_ranges(units@),
                        units@.len() as int,
                    )
                    &&& iommu::spec::reserved(table@, reserved@)
                    &&& spec::root_ram(table@, regions@)
                    &&& ones matches Some(f) ==> {
                        &&& layout.pool.contains(f as nat)
                        &&& table@.contains_key(f as nat)
                        &&& table@[f as nat] is Reserved
                    }
                },
                Err(Refusal::Reserved(memory)) => reserved@.contains(memory) && !memory.valid(),
                Err(Refusal::ReservedUnit { memory, unit }) => {
                    &&& reserved@.contains(memory)
                    &&& units@.contains(unit)
                    &&& iommu::spec::share(memory, unit)
                },
                Err(Refusal::Unit(unit)) => units@.contains(unit) && !unit.valid(),
                Err(Refusal::Ones(f)) => {
                    &&& ones == Some(f)
                    &&& !layout.pool.contains(f as nat) || build::spec::covered(
                        iommu::spec::unit_ranges(units@),
                        f as nat,
                    )
                },
                Err(refusal) => refusal is Map ==> !(spec::frame_limit(address_sizes) <= usize::MAX
                    && crate::region::spec::valid(
                    spec::table_regions(regions@),
                    spec::frame_limit(address_sizes) as nat,
                )),
            },
    {
        let limit = frame_limit(address_sizes);
        let described = table_regions(regions);
        let hv = hv_ranges(layout);
        let mut table = FrameTable::boot_iommu(
            described.as_slice(),
            limit,
            hv.as_slice(),
            reserved,
            units,
        )?;
        proof {
            proofs::lemma_hv_frames(table@, layout.hv());
            proofs::lemma_root_ram(
                table@,
                regions@,
                limit as nat,
                hv@,
                iommu::spec::reserved_ranges(reserved@),
                iommu::spec::unit_ranges(units@),
            );
        }
        let ghost booted = table@;
        if let Some(frame) = ones {
            let pool = layout.pool;
            if frame < pool.start || frame >= pool.end || kept(units, frame) {
                return Err(Refusal::Ones(frame));
            }
            proof {
                assert(layout.hv()[1] == layout.pool);
                assert(layout.hv()[1].contains(frame as nat) && booted.contains_key(frame as nat)
                    && booted[frame as nat] is Hv);
                // Frames past the codes are reserved, so this one has a code, and `lend` takes it.
                assert(table@[frame as nat] == table.state(frame as nat));
            }
            if table.lend(frame).is_err() {
                return Err(Refusal::Ones(frame));
            }
            proof {
                proofs::lemma_lent(booted, layout.hv(), regions@, reserved@, units@, frame);
            }
        }
        Ok(table)
    }
}

/// Whether the MMIO of one of `units`, which are all valid, holds frame `frame`.
fn kept(units: &[Unit], frame: u64) -> (held: bool)
    requires
        forall|k: int| 0 <= k < units@.len() ==> (#[trigger] units@[k]).valid(),
    ensures
        held == build::spec::covered(iommu::spec::unit_ranges(units@), frame as nat),
{
    let ghost ranges = iommu::spec::unit_ranges(units@);
    let mut i = 0;
    while i < units.len()
        invariant
            i <= units@.len(),
            ranges == iommu::spec::unit_ranges(units@),
            ranges.len() == units@.len(),
            forall|k: int| 0 <= k < units@.len() ==> (#[trigger] units@[k]).valid(),
            forall|k: int| 0 <= k < i ==> !(ranges[k].start <= frame < #[trigger] ranges[k].end()),
        decreases units@.len() - i,
    {
        assert(ranges[i as int] == units@[i as int].spec_frames());
        let inside = match units[i].frames() {
            Some(range) => range.start <= frame && frame - range.start < range.pages,
            None => false,
        };
        if inside {
            return true;
        }
        i += 1;
    }
    false
}

/// The kind, in the table, of memory that hv-boot classifies as `kind`.
fn region_kind(kind: Kind) -> (table_kind: RegionKind)
    ensures
        table_kind == spec::region_kind(kind),
{
    match kind {
        Kind::Ram => RegionKind::Ram,
        Kind::Hv => RegionKind::Hv,
        Kind::Firmware(_) => RegionKind::Reserved,
    }
}

/// hv-boot's `regions` as the table's.
fn table_regions(regions: &[hv_boot::regions::Region]) -> (described: Vec<Region>)
    ensures
        described@ == spec::table_regions(regions@),
{
    let mut described: Vec<Region> = Vec::with_capacity(regions.len());
    let mut i = 0;
    while i < regions.len()
        invariant
            i <= regions@.len(),
            described@ == spec::table_regions(regions@.take(i as int)),
        decreases regions@.len() - i,
    {
        let region = regions[i];
        described.push(
            Region { start: region.start, pages: region.pages, kind: region_kind(region.kind) },
        );
        assert(regions@.take(i + 1) =~= regions@.take(i as int).push(region));
        assert(spec::table_regions(regions@.take(i + 1)) =~= spec::table_regions(
            regions@.take(i as int),
        ).push(spec::table_region(region)));
        i += 1;
    }
    assert(regions@.take(regions@.len() as int) =~= regions@);
    described
}

/// hv's ranges in `layout` (`Layout::hv`), as the table's: the empty ones, such as an absent
/// persistent log region, have no frames to keep.
fn hv_ranges(layout: &Layout) -> (ranges: Vec<Range>)
    ensures
        ranges@ == spec::nonempty(layout.hv()),
{
    let frames = [
        layout.image,
        layout.pool,
        layout.trampoline,
        layout.persistent_log,
        layout.page_tables,
        layout.stack,
        layout.boot_info,
        layout.memory_map,
    ];
    assert(frames@ =~= layout.hv());
    let mut ranges: Vec<Range> = Vec::with_capacity(frames.len());
    let mut i = 0;
    while i < frames.len()
        invariant
            i <= frames@.len(),
            frames@ == layout.hv(),
            ranges@ == spec::nonempty(frames@.take(i as int)),
        decreases frames@.len() - i,
    {
        let held = frames[i];
        assert(frames@.take(i + 1).drop_last() =~= frames@.take(i as int));
        if held.start < held.end {
            ranges.push(Range { start: held.start, pages: held.end - held.start });
        }
        i += 1;
    }
    assert(frames@.take(frames@.len() as int) =~= frames@);
    ranges
}

} // verus!
