// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The IOMMU's windows (§4.2, VT-d first): the memory that devices keep using for DMA, which the
//! root may access, and the MMIO that hv keeps from the root for the IOMMU, such as each unit's
//! registers, as the frames that their bytes touch. They come from whichever IOMMU the platform
//! has: VT-d's DMAR (hv-iommu's `dmar::take`) or, later, AMD-Vi's IVRS. hv's glue only copies the
//! records' fields out of the table: which frames they touch, and which records hv refuses, is
//! decided here.

use alloc::vec::Vec;

use super::build::{Range, Refusal};
use super::*;
use crate::region::Region;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Memory that devices keep using for DMA: its first byte and its last. hv keeps it reserved, and
/// the root identity domain maps it. VT-d's RMRRs give it; on AMD-Vi, the IVMDs with the unity or
/// the exclusion flag will.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reserved {
    pub base: u64,
    pub last: u64,
}

/// MMIO that hv keeps from the root for the IOMMU, such as a unit's registers: its first byte, and
/// a size field whose bits 3:0 say that it takes 2^n pages of 4 KiB, as a DRHD's does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unit {
    pub base: u64,
    pub size: u8,
}

/// The widest DMA addresses, in bits, that the root identity domain's 4-level tables translate.
pub const DOMAIN_BITS: u64 = 48;

/// The bytes of a unit's registers, as its size field gives them.
pub fn register_bytes(size: u8) -> (bytes: u64)
    ensures
        bytes == spec::register_bytes(size),
        0x1000 <= bytes <= 0x800_0000,
{
    proof {
        proofs::lemma_register_bytes(size);
    }
    0x1000u64 << ((size & 0xf) as u64)
}

/// The frames that bytes `base..=last` touch: from the one that holds `base` to the one that
/// holds `last`.
fn frames_touched(base: u64, last: u64) -> (range: Range)
    requires
        base <= last,
    ensures
        range == spec::touched(base as nat, last as nat),
        range.end() <= 0x10_0000_0000_0000,
{
    proof {
        proofs::lemma_touched(base as nat, last as nat);
    }
    let start = base / 0x1000;
    Range { start, pages: last / 0x1000 + 1 - start }
}

impl Reserved {
    /// The frames that the region touches, or `None` if its last byte comes before its first.
    pub fn frames(&self) -> (range: Option<Range>)
        ensures
            match range {
                Some(range) => {
                    &&& self.valid()
                    &&& range == self.spec_frames()
                    &&& range.end() <= 0x10_0000_0000_0000
                },
                None => !self.valid(),
            },
    {
        if self.base > self.last {
            None
        } else {
            Some(frames_touched(self.base, self.last))
        }
    }
}

impl Unit {
    /// The frames that the registers touch, or `None` if they run past the end of the address
    /// space.
    pub fn frames(&self) -> (range: Option<Range>)
        ensures
            match range {
                Some(range) => {
                    &&& self.valid()
                    &&& range == self.spec_frames()
                    &&& range.end() <= 0x10_0000_0000_0000
                },
                None => !self.valid(),
            },
    {
        let last = self.base.checked_add(register_bytes(self.size) - 1)?;
        Some(frames_touched(self.base, last))
    }
}

impl FrameTable {
    /// Builds the table that hv boots with, as [`FrameTable::boot`] does, from the IOMMU's records:
    /// the frames that `reserved` memory touches are reserved, and the frames that `units` touch
    /// are hv's. Refuses reserved memory whose last byte comes before its first, or that shares a
    /// frame with a unit's, and a unit that runs past the end of the address space.
    pub fn boot_iommu(
        regions: &[Region],
        limit: u64,
        hv: &[Range],
        reserved: &[Reserved],
        units: &[Unit],
    ) -> (result: Result<FrameTable, Refusal>)
        ensures
            match result {
                Ok(table) => {
                    &&& table.wf()
                    &&& table.spec_frames() == limit
                    &&& build::spec::booting(table@)
                    &&& table@ == build::spec::booted(
                        regions@,
                        limit as nat,
                        hv@,
                        spec::reserved_ranges(reserved@),
                        spec::unit_ranges(units@),
                    )
                    &&& build::spec::hv_ranges(table@, hv@, hv@.len() as int)
                    &&& build::spec::hv_ranges(
                        table@,
                        spec::unit_ranges(units@),
                        units@.len() as int,
                    )
                    &&& spec::reserved(table@, reserved@)
                    &&& forall|k: int| 0 <= k < units@.len() ==> (#[trigger] units@[k]).valid()
                },
                Err(Refusal::Reserved(memory)) => reserved@.contains(memory) && !memory.valid(),
                Err(Refusal::ReservedUnit { memory, unit }) => {
                    &&& reserved@.contains(memory)
                    &&& units@.contains(unit)
                    &&& spec::share(memory, unit)
                },
                Err(Refusal::Unit(unit)) => units@.contains(unit) && !unit.valid(),
                Err(refusal) => {
                    &&& !(refusal is Ones)
                    &&& refusal is Map ==> !(build::LOW_FRAMES <= limit <= usize::MAX
                        && crate::region::spec::valid(regions@, limit as nat))
                },
            },
    {
        let mut kept: Vec<Range> = Vec::new();
        let mut i = 0;
        while i < units.len()
            invariant
                i <= units@.len(),
                kept@ == spec::unit_ranges(units@.take(i as int)),
                forall|j: int| 0 <= j < i ==> (#[trigger] units@[j]).valid(),
            decreases units@.len() - i,
        {
            let unit = units[i];
            let range = match unit.frames() {
                Some(range) => range,
                None => {
                    assert(units@[i as int] == unit);
                    return Err(Refusal::Unit(unit));
                },
            };
            kept.push(range);
            assert(units@.take(i + 1) =~= units@.take(i as int).push(unit));
            i += 1;
        }
        assert(units@.take(units@.len() as int) =~= units@);
        let mut firmware: Vec<Range> = Vec::new();
        let mut i = 0;
        while i < reserved.len()
            invariant
                i <= reserved@.len(),
                kept@ == spec::unit_ranges(units@),
                forall|j: int| 0 <= j < units@.len() ==> (#[trigger] units@[j]).valid(),
                firmware@ == spec::reserved_ranges(reserved@.take(i as int)),
                forall|j: int| 0 <= j < i ==> (#[trigger] reserved@[j]).valid(),
                forall|j: int, k: int|
                    #![trigger reserved@[j], units@[k]]
                    0 <= j < i && 0 <= k < units@.len() ==> !spec::share(reserved@[j], units@[k]),
            decreases reserved@.len() - i,
        {
            let memory = reserved[i];
            let range = match memory.frames() {
                Some(range) => range,
                None => {
                    assert(reserved@[i as int] == memory);
                    return Err(Refusal::Reserved(memory));
                },
            };
            let mut k = 0;
            proof {
                proofs::lemma_unit_ranges_len(units@);
            }
            while k < kept.len()
                invariant
                    i < reserved@.len(),
                    memory == reserved@[i as int],
                    k <= kept@.len(),
                    kept@ == spec::unit_ranges(units@),
                    kept@.len() == units@.len(),
                    forall|j: int| 0 <= j < units@.len() ==> (#[trigger] units@[j]).valid(),
                    firmware@ == spec::reserved_ranges(reserved@.take(i as int)),
                    forall|j: int| 0 <= j < i ==> (#[trigger] reserved@[j]).valid(),
                    forall|j: int, l: int|
                        #![trigger reserved@[j], units@[l]]
                        0 <= j < i && 0 <= l < units@.len() ==> !spec::share(
                            reserved@[j],
                            units@[l],
                        ),
                    range == memory.spec_frames(),
                    range.end() <= 0x10_0000_0000_0000,
                    forall|l: int| 0 <= l < k ==> !spec::share(memory, #[trigger] units@[l]),
                decreases kept@.len() - k,
            {
                proof {
                    proofs::lemma_unit_range(units@, k as int);
                }
                let unit = kept[k];
                if range.start < unit.start + unit.pages && unit.start < range.start + range.pages {
                    assert(units@[k as int] == units[k as int]);
                    return Err(Refusal::ReservedUnit { memory, unit: units[k] });
                }
                k += 1;
            }
            firmware.push(range);
            assert(reserved@.take(i + 1) =~= reserved@.take(i as int).push(memory));
            i += 1;
        }
        assert(reserved@.take(reserved@.len() as int) =~= reserved@);
        let table = FrameTable::boot(regions, limit, hv, &firmware, &kept)?;
        proof {
            proofs::lemma_reserved(table@, regions@, limit as nat, hv@, reserved@, units@);
        }
        Ok(table)
    }

    /// The first frame past those that the root identity domain maps, on IOMMU units whose DMA
    /// reaches physical addresses `bits` wide (VT-d: the DMAR's Host Address Width field plus
    /// one), with `reserved` memory: the lowest of
    /// - the table's limit;
    /// - the first frame past the widest addresses that both the units and the domain's 4-level
    ///   tables translate ([`DOMAIN_BITS`]);
    /// - the first frame past the memory that the platform describes: the table's span (the first
    ///   4 GiB, and the memory map's RAM and hv's regions) and the reserved memory.
    ///
    /// The domain maps every frame below it except hv's, and no frame past it, so its tables grow
    /// with the memory that the platform describes, not with the address width. A device's DMA
    /// above that memory, such as peer-to-peer DMA to another device's high BAR, faults.
    pub fn domain_bound(&self, bits: u64, reserved: &[Reserved]) -> (bound: u64)
        ensures
            bound == spec::domain_bound(self.spec_frames(), self.spec_span(), bits, reserved@),
            bound <= self.spec_frames(),
    {
        let bits = if bits < DOMAIN_BITS {
            bits
        } else {
            DOMAIN_BITS
        };
        let width = if bits < 12 {
            1
        } else {
            1u64 << (bits - 12)
        };
        let mut described = self.span();
        let mut i = 0;
        while i < reserved.len()
            invariant
                i <= reserved@.len(),
                described == spec::described(self.spec_span(), reserved@.take(i as int)),
            decreases reserved@.len() - i,
        {
            let end = match reserved[i].frames() {
                Some(frames) => frames.start + frames.pages,
                None => 0,
            };
            if end > described {
                described = end;
            }
            assert(reserved@.take(i + 1).drop_last() =~= reserved@.take(i as int));
            i += 1;
        }
        assert(reserved@.take(reserved@.len() as int) =~= reserved@);
        let limit = self.frames();
        if limit <= width && limit <= described {
            limit
        } else if width <= described {
            width
        } else {
            described
        }
    }
}

} // verus!
