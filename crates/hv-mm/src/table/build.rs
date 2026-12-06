// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Building the table at boot from the memory map (§4.2).

use alloc::vec;
use core::fmt;

use super::*;
use crate::region::{Region, RegionKind};
use crate::table::iommu::{Reserved, Unit};
#[cfg(verus_only)]
use crate::table::spec::{state_of, valid_code, with_range};
#[cfg(verus_only)]
use hv_spec::state::FrameState;

#[cfg(verus_keep_ghost)]
pub(crate) mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The frames below 4 GiB, where platforms place the chipset's MMIO: the table always has codes
/// for them.
pub const LOW_FRAMES: u64 = 0x10_0000;

/// The frames `start..start + pages`, which a boot step names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Range {
    pub start: u64,
    pub pages: u64,
}

/// Why hv refuses to start: the table it builds at boot can't hold what the platform describes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The memory map's regions are empty, unsorted, overlapping, or beyond the platform's
    /// physical addresses, or those don't reach 4 GiB, or have more frames than a `usize` counts.
    Map,
    /// Memory that hv keeps for itself isn't all the root's RAM: the memory map doesn't list it
    /// as RAM, or it overlaps another of hv's ranges.
    Hv(Range),
    /// A firmware range that the root may access holds hv's memory, or ends beyond the platform's
    /// physical addresses.
    Firmware(Range),
    /// MMIO that hv keeps from the root holds RAM: the root's, or hv's own, which the MMIO would
    /// shadow once it decodes.
    KeptRam(Range),
    /// MMIO that hv keeps from the root lies above the table's span, frames `0..span`: the table
    /// can't make it hv's, and the root would reach it as reserved.
    KeptAboveSpan { range: Range, span: u64 },
    /// Memory that devices keep using for DMA ends before it begins.
    Reserved(Reserved),
    /// Memory that devices keep using for DMA shares a frame with MMIO that hv keeps from the root
    /// and its devices for the IOMMU, such as a remapping unit's registers.
    ReservedUnit { memory: Reserved, unit: Unit },
    /// MMIO that hv keeps for the IOMMU runs past the end of the address space.
    Unit(Unit),
    /// The frame of all ones that the root is to read at the configuration pages of the PCI
    /// functions that hv hides isn't in hv's boot pool, or holds MMIO that hv keeps.
    Ones(u64),
}

impl FrameTable {
    /// Builds the table that hv boots with (§4.2), in order: the one that the memory map
    /// `regions` describes below `limit`; with `hv`, the memory that hv keeps for itself and the
    /// map lists as RAM, made hv's; with the `firmware` ranges reserved; and with the `kept` MMIO,
    /// such as the IOMMU's registers, made hv's. hv refuses to start on an error, which names the
    /// range at fault: only hv's frames are out of the root's reach.
    pub fn boot(
        regions: &[Region],
        limit: u64,
        hv: &[Range],
        firmware: &[Range],
        kept: &[Range],
    ) -> (result: Result<FrameTable, Refusal>)
        ensures
            match result {
                Ok(table) => {
                    &&& table.wf()
                    &&& table.spec_frames() == limit
                    &&& spec::booting(table@)
                    &&& table@ == spec::booted(regions@, limit as nat, hv@, firmware@, kept@)
                    &&& spec::hv_ranges(table@, hv@, hv@.len() as int)
                    &&& spec::hv_ranges(table@, kept@, kept@.len() as int)
                    &&& forall|i: int|
                        0 <= i < firmware@.len() ==> #[trigger] firmware@[i].end() <= limit
                },
                Err(refusal) => {
                    &&& refusal is Map || refusal is Hv || refusal is Firmware || refusal is KeptRam
                        || refusal is KeptAboveSpan
                    &&& refusal is Map ==> !(LOW_FRAMES <= limit <= usize::MAX
                        && crate::region::spec::valid(regions@, limit as nat))
                },
            },
    {
        if limit < LOW_FRAMES || usize::try_from(limit).is_err() || !crate::region::check(
            regions,
            limit,
        ) {
            return Err(Refusal::Map);
        }
        let mut table = FrameTable::new(regions, limit);
        let ghost initial = table@;
        let mut i = 0;
        while i < hv.len()
            invariant
                i <= hv@.len(),
                table.wf(),
                table.spec_frames() == limit,
                spec::booting(table@),
                table@ == spec::with_ranges(initial, hv@.take(i as int), FrameState::Hv),
                spec::hv_ranges(table@, hv@, i as int),
            decreases hv@.len() - i,
        {
            let range = hv[i];
            let ghost before = table@;
            if table.carve(range.start, range.pages).is_err() {
                return Err(Refusal::Hv(range));
            }
            proof {
                proofs::lemma_hv_range_added(before, table@, hv@, i as int, limit as nat);
            }
            assert(hv@.take(i + 1).drop_last() =~= hv@.take(i as int));
            i += 1;
        }
        assert(hv@.take(hv@.len() as int) =~= hv@);
        let ghost carved = table@;
        let mut i = 0;
        while i < firmware.len()
            invariant
                i <= firmware@.len(),
                table.wf(),
                table.spec_frames() == limit,
                spec::booting(table@),
                table@ == spec::with_ranges(carved, firmware@.take(i as int), FrameState::Reserved),
                spec::hv_ranges(table@, hv@, hv@.len() as int),
                forall|j: int| 0 <= j < i ==> #[trigger] firmware@[j].end() <= limit,
            decreases firmware@.len() - i,
        {
            let range = firmware[i];
            let ghost before = table@;
            if table.reserve(range.start, range.pages).is_err() {
                return Err(Refusal::Firmware(range));
            }
            proof {
                proofs::lemma_hv_ranges_kept(
                    before,
                    table@,
                    range,
                    FrameState::Reserved,
                    hv@,
                    hv@.len() as int,
                );
            }
            assert(firmware@.take(i + 1).drop_last() =~= firmware@.take(i as int));
            i += 1;
        }
        assert(firmware@.take(firmware@.len() as int) =~= firmware@);
        let ghost reserved = table@;
        // Kept MMIO mustn't lie over hv's memory either, such as its image or its boot pool, which
        // the MMIO would shadow once it decodes; `claim` refuses the root's RAM. This reads the
        // table before any claim, so a range that `kept` lists twice still claims its frames twice.
        let mut i = 0;
        while i < kept.len()
            invariant
                i <= kept@.len(),
                table.wf(),
                table.spec_frames() == limit,
                spec::booting(table@),
                table@ == reserved,
                spec::hv_ranges(table@, hv@, hv@.len() as int),
                forall|j: int| 0 <= j < firmware@.len() ==> #[trigger] firmware@[j].end() <= limit,
            decreases kept@.len() - i,
        {
            let range = kept[i];
            let span = table.codes.len() as u64;
            if range.pages > span || range.start > span - range.pages {
                return Err(Refusal::KeptAboveSpan { range, span });
            }
            if table.has_code(range.start, range.start + range.pages, HV) {
                return Err(Refusal::KeptRam(range));
            }
            i += 1;
        }
        let mut i = 0;
        while i < kept.len()
            invariant
                i <= kept@.len(),
                table.wf(),
                table.spec_frames() == limit,
                spec::booting(table@),
                table@ == spec::with_ranges(reserved, kept@.take(i as int), FrameState::Hv),
                spec::hv_ranges(table@, hv@, hv@.len() as int),
                spec::hv_ranges(table@, kept@, i as int),
                forall|j: int| 0 <= j < firmware@.len() ==> #[trigger] firmware@[j].end() <= limit,
            decreases kept@.len() - i,
        {
            let range = kept[i];
            let span = table.codes.len() as u64;
            if range.pages > span || range.start > span - range.pages {
                return Err(Refusal::KeptAboveSpan { range, span });
            }
            let ghost before = table@;
            if table.claim(range.start, range.pages).is_err() {
                return Err(Refusal::KeptRam(range));
            }
            proof {
                proofs::lemma_hv_ranges_kept(
                    before,
                    table@,
                    range,
                    FrameState::Hv,
                    hv@,
                    hv@.len() as int,
                );
                proofs::lemma_hv_range_added(before, table@, kept@, i as int, limit as nat);
            }
            assert(kept@.take(i + 1).drop_last() =~= kept@.take(i as int));
            i += 1;
        }
        assert(kept@.take(kept@.len() as int) =~= kept@);
        Ok(table)
    }

    /// Builds the table from the memory map: RAM regions are the root's, hv's regions are hv's,
    /// and every other frame below `limit`, the number of frames that the platform's physical
    /// addresses reach, is reserved. The codes span the first 4 GiB and the RAM and hv regions:
    /// a reserved region above them, such as the HyperTransport hole that AMD platforms reserve
    /// below 1 TiB, takes no codes.
    pub fn new(regions: &[Region], limit: u64) -> (table: FrameTable)
        requires
            crate::region::spec::valid(regions@, limit as nat),
            LOW_FRAMES <= limit <= usize::MAX,
        ensures
            table.wf(),
            table.spec_frames() == limit,
            table@ == spec::initial(regions@, limit as nat),
            spec::booting(table@),
    {
        // Every frame outside the RAM and hv regions is reserved: reserved regions need no codes.
        let mut span = LOW_FRAMES;
        let mut i = 0;
        while i < regions.len()
            invariant
                crate::region::spec::valid(regions@, limit as nat),
                i <= regions@.len(),
                LOW_FRAMES <= span <= limit,
                forall|j: int|
                    0 <= j < i && !(regions@[j].kind is Reserved) ==> #[trigger] regions@[j].end()
                        <= span,
            decreases regions@.len() - i,
        {
            let region = regions[i];
            assert(regions@[i as int].fits(limit as nat));
            match region.kind {
                RegionKind::Reserved => {},
                _ => {
                    if region.start + region.pages > span {
                        span = region.start + region.pages;
                    }
                },
            }
            i += 1;
        }
        let mut table = FrameTable { codes: vec![RESERVED; span as usize], limit, hv: 0, root: 0 };
        assert(table@ =~= spec::described(regions@, 0, limit as nat));
        proof {
            assert forall|f: nat| f < limit implies #[trigger] table@[f]
                == FrameState::Reserved by {}
            proofs::lemma_none_counted(table@, limit as nat);
        }
        let mut i = 0;
        while i < regions.len()
            invariant
                crate::region::spec::valid(regions@, limit as nat),
                i <= regions@.len(),
                table.inv(),
                table.counted(),
                table.limit == limit,
                table.codes@.len() == span,
                forall|j: int|
                    0 <= j < regions@.len() && !(regions@[j].kind is Reserved)
                        ==> #[trigger] regions@[j].end() <= span,
                table@ == spec::described(regions@, i as int, limit as nat),
                spec::booting(table@),
            decreases regions@.len() - i,
        {
            let region = regions[i];
            assert(regions@[i as int].fits(limit as nat));
            match region.kind {
                RegionKind::Ram => table.set_range(region.start, region.start + region.pages, ROOT),
                RegionKind::Hv => table.set_range(region.start, region.start + region.pages, HV),
                RegionKind::Reserved => {
                    proof {
                        proofs::lemma_described_reserved(regions@, i as int, limit as nat);
                    }
                },
            }
            i += 1;
        }
        table
    }

    /// Marks frames `start..start + pages` reserved: a range that the firmware keeps and the root
    /// may access, such as an RMRR or an ACPI table. hv marks them before it allocates anything.
    /// Fails, changing nothing, if the range leaves the table or holds frames of hv's.
    pub fn reserve(&mut self, start: u64, pages: u64) -> (result: Result<(), Error>)
        requires
            old(self).wf(),
            spec::booting(old(self)@),
        ensures
            final(self).wf(),
            final(self).spec_frames() == old(self).spec_frames(),
            spec::booting(final(self)@),
            result is Ok <==> start + pages <= old(self).spec_frames() && forall|f: nat|
                start <= f < start + pages ==> !(#[trigger] old(self)@[f] is Hv),
            match result {
                Ok(()) => final(self)@ == with_range(
                    old(self)@,
                    start as nat,
                    (start + pages) as nat,
                    FrameState::Reserved,
                ),
                Err(_) => final(self)@ == old(self)@,
            },
    {
        if pages > self.limit || start > self.limit - pages {
            return Err(Error::Invalid);
        }
        let ghost initial = self@;
        let end = (start + pages).min(self.codes.len() as u64);
        if start < end {
            if self.has_code(start, end, HV) {
                return Err(Error::Invalid);
            }
            self.set_range(start, end, RESERVED);
        }
        assert(self@ =~= with_range(
            initial,
            start as nat,
            (start + pages) as nat,
            FrameState::Reserved,
        ));
        Ok(())
    }

    /// Gives hv frames `start..start + pages` of MMIO that it keeps from the root, such as the
    /// IOMMU's registers. Fails, changing nothing, if the range leaves the codes' span (the first
    /// 4 GiB, and the RAM and hv regions of the memory map) or holds RAM.
    pub fn claim(&mut self, start: u64, pages: u64) -> (result: Result<(), Error>)
        requires
            old(self).wf(),
            spec::booting(old(self)@),
        ensures
            final(self).wf(),
            final(self).spec_frames() == old(self).spec_frames(),
            spec::booting(final(self)@),
            result is Ok <==> start + pages <= old(self).spec_span() && forall|f: nat|
                start <= f < start + pages ==> !(#[trigger] old(self)@[f] is Root),
            match result {
                Ok(()) => final(self)@ == with_range(
                    old(self)@,
                    start as nat,
                    (start + pages) as nat,
                    FrameState::Hv,
                ),
                Err(_) => final(self)@ == old(self)@,
            },
    {
        let span = self.codes.len() as u64;
        if pages > span || start > span - pages || self.has_code(start, start + pages, ROOT) {
            return Err(Error::Invalid);
        }
        self.set_range(start, start + pages, HV);
        Ok(())
    }

    /// Gives hv frames `start..start + pages` of the root's RAM that hv keeps for itself, such as
    /// its image and its boot-time pool, which the memory map lists as RAM. Fails, changing
    /// nothing, unless every frame is the root's.
    pub fn carve(&mut self, start: u64, pages: u64) -> (result: Result<(), Error>)
        requires
            old(self).wf(),
            spec::booting(old(self)@),
        ensures
            final(self).wf(),
            final(self).spec_frames() == old(self).spec_frames(),
            spec::booting(final(self)@),
            result is Ok <==> start + pages <= old(self).spec_span() && forall|f: nat|
                start <= f < start + pages ==> #[trigger] old(self)@[f] is Root,
            match result {
                Ok(()) => final(self)@ == with_range(
                    old(self)@,
                    start as nat,
                    (start + pages) as nat,
                    FrameState::Hv,
                ),
                Err(_) => final(self)@ == old(self)@,
            },
    {
        let span = self.codes.len() as u64;
        if pages > span || start > span - pages || !self.all_code(start, start + pages, ROOT) {
            return Err(Error::Invalid);
        }
        self.set_range(start, start + pages, HV);
        Ok(())
    }

    /// Marks frame `frame`, one of hv's, reserved: a frame that hv gives the root to read, such as
    /// the frame of all ones that the root reads at the configuration pages of the PCI functions
    /// that hv hides. Fails, changing nothing, unless the frame has a code and is hv's.
    pub(super) fn lend(&mut self, frame: u64) -> (result: Result<(), Error>)
        requires
            old(self).wf(),
            spec::booting(old(self)@),
        ensures
            final(self).wf(),
            final(self).spec_frames() == old(self).spec_frames(),
            spec::booting(final(self)@),
            result is Ok <==> frame < old(self).spec_span() && old(self)@[frame as nat] is Hv,
            match result {
                Ok(()) => final(self)@ == with_range(
                    old(self)@,
                    frame as nat,
                    (frame + 1) as nat,
                    FrameState::Reserved,
                ),
                Err(_) => final(self)@ == old(self)@,
            },
    {
        let span = self.codes.len() as u64;
        if frame >= span || !self.all_code(frame, frame + 1, HV) {
            return Err(Error::Invalid);
        }
        self.set_range(frame, frame + 1, RESERVED);
        Ok(())
    }

    /// Whether every frame in `start..end` has code `code`.
    fn all_code(&self, start: u64, end: u64, code: u16) -> (all: bool)
        requires
            self.inv(),
            start <= end <= self.codes@.len(),
        ensures
            all <==> forall|f: nat| start <= f < end ==> #[trigger] self@[f] == state_of(code),
    {
        let mut frame = start;
        while frame < end
            invariant
                self.inv(),
                start <= frame <= end <= self.codes@.len(),
                forall|f: nat| start <= f < frame ==> self@[f] == state_of(code),
            decreases end - frame,
        {
            if self.codes[frame as usize] != code {
                assert(self@[frame as nat] != state_of(code));
                return false;
            }
            frame += 1;
        }
        true
    }

    /// Whether a frame in `start..end` has code `code`.
    fn has_code(&self, start: u64, end: u64, code: u16) -> (found: bool)
        requires
            self.inv(),
            start <= end <= self.codes@.len(),
        ensures
            found <==> exists|f: nat| start <= f < end && #[trigger] self@[f] == state_of(code),
    {
        let mut frame = start;
        while frame < end
            invariant
                self.inv(),
                start <= frame <= end <= self.codes@.len(),
                forall|f: nat| start <= f < frame ==> self@[f] != state_of(code),
            decreases end - frame,
        {
            if self.codes[frame as usize] == code {
                assert(self@[frame as nat] == state_of(code));
                return true;
            }
            frame += 1;
        }
        false
    }

    /// Gives frames `start..end`, which have codes, the owner that `code` stands for.
    fn set_range(&mut self, start: u64, end: u64, code: u16)
        requires
            old(self).inv(),
            old(self).counted(),
            start <= end <= old(self).codes@.len(),
            valid_code(code),
        ensures
            final(self).inv(),
            final(self).counted(),
            final(self).limit == old(self).limit,
            final(self).codes@.len() == old(self).codes@.len(),
            final(self)@ == with_range(old(self)@, start as nat, end as nat, state_of(code)),
    {
        let ghost (initial, limit, len) = (self@, self.limit, self.codes@.len());
        let mut frame = start;
        while frame < end
            invariant
                start <= frame <= end <= self.codes@.len() <= self.limit,
                self.limit == limit,
                self.codes@.len() == len,
                self.inv(),
                self.counted(),
                valid_code(code),
                self@ == with_range(initial, start as nat, frame as nat, state_of(code)),
            decreases end - frame,
        {
            self.write(frame, code);
            frame += 1;
            assert(self@ =~= with_range(initial, start as nat, frame as nat, state_of(code)));
        }
    }
}

/// Shows the range as the physical addresses it spans, for hv's log. Verus has no model of
/// `core::fmt`, so it skips this (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for Range {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let start = u128::from(self.start) << 12;
        write!(
            f,
            "{start:#x}..{:#x}",
            start + (u128::from(self.pages) << 12)
        )
    }
}

/// Says why hv refuses to start, for its log. Verus skips this, as it does `Range`'s. The IOMMU's
/// records go by VT-d's names, the only IOMMU that hv drives yet.
#[verifier::external]
impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refusal::Map => f.write_str(
                "the memory map's regions are empty, unsorted, overlapping, or beyond the \
                 physical addresses, or those don't reach 4 GiB",
            ),
            Refusal::Hv(range) => {
                write!(
                    f,
                    "memory {range} that hv keeps for itself isn't RAM in the memory map, or \
                     overlaps another of its ranges"
                )
            },
            Refusal::Firmware(range) => {
                write!(
                    f,
                    "firmware range {range} holds hv's memory or lies beyond the physical \
                     addresses"
                )
            },
            Refusal::KeptRam(range) => {
                write!(f, "MMIO {range} that hv keeps from the root holds RAM")
            },
            Refusal::KeptAboveSpan { range, span } => {
                write!(
                    f,
                    "MMIO {range} that hv keeps from the root lies above the frame table's \
                     span, which ends at {:#x}",
                    u128::from(*span) << 12
                )
            },
            Refusal::Reserved(memory) => {
                write!(f, "the DMAR's RMRR {:#x}..={:#x} ends before it begins", memory.base, memory.last)
            },
            Refusal::ReservedUnit { memory, unit } => {
                write!(
                    f,
                    "the DMAR's RMRR {:#x}..={:#x} shares a frame with the registers of the \
                     remapping unit at {:#x}",
                    memory.base,
                    memory.last,
                    unit.base
                )
            },
            Refusal::Unit(unit) => {
                write!(
                    f,
                    "the registers of the DMAR's remapping unit at {:#x}, of size field {:#x}, \
                     run past the end of the address space",
                    unit.base,
                    unit.size
                )
            },
            Refusal::Ones(frame) => {
                write!(
                    f,
                    "the frame of all ones at {:#x}, which hides PCI functions from the root, isn't \
                     in hv's boot pool, or holds MMIO that hv keeps",
                    u128::from(*frame) << 12
                )
            },
        }
    }
}

} // verus!
