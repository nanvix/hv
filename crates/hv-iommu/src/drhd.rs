// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The remapping units that the DMAR's DRHD structures describe (§8.3), which hv drives. The
//! boot path parses the DMAR (hv-acpi) and hands the DRHDs here, so that hv takes over every
//! unit with valid, distinct register pages on the PCI segment that it supports.

use vstd::prelude::*;

#[cfg(test)]
mod tests;

verus! {

/// What hv uses of a DRHD structure: the unit's register base, its PCI segment, and its flags,
/// of which bit 0 is INCLUDE_PCI_ALL.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Drhd {
    pub base: u64,
    pub segment: u16,
    pub flags: u8,
}

/// Why hv can't drive the units that the DMAR describes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Invalid {
    /// The DMAR describes no unit, so no DMA would be translated.
    NoUnit,
    /// A unit is on a PCI segment other than 0, the only one that hv supports.
    Segment,
    /// A unit's register base is 0 or not 4-KByte-aligned.
    Base,
    /// Two units share a register base.
    Duplicate,
}

/// The units are valid: at least one, each on segment 0 with a nonzero, 4-KByte-aligned register
/// base, and no two with the same base.
pub open spec fn valid(units: Seq<Drhd>) -> bool {
    &&& units.len() > 0
    &&& forall|i: int|
        0 <= i < units.len() ==> {
            &&& #[trigger] units[i].segment == 0
            &&& units[i].base != 0
            &&& units[i].base & 0xfff == 0
        }
    &&& forall|i: int, j: int|
        0 <= i < j < units.len() ==> #[trigger] units[i].base != #[trigger] units[j].base
}

/// Checks the units that the DMAR describes.
pub fn check(units: &[Drhd]) -> (r: Result<(), Invalid>)
    ensures
        r is Ok <==> valid(units@),
{
    let mut i: usize = 0;
    while i < units.len()
        invariant
            i <= units.len(),
            forall|k: int|
                0 <= k < i ==> {
                    &&& #[trigger] units@[k].segment == 0
                    &&& units@[k].base != 0
                    &&& units@[k].base & 0xfff == 0
                },
            forall|k: int, l: int|
                0 <= k < l < i ==> #[trigger] units@[k].base != #[trigger] units@[l].base,
        decreases units.len() - i,
    {
        let unit = units[i];
        if unit.segment != 0 {
            return Err(Invalid::Segment);
        }
        if unit.base == 0 || unit.base & 0xfff != 0 {
            return Err(Invalid::Base);
        }
        let mut j: usize = 0;
        while j < i
            invariant
                j <= i < units.len(),
                unit == units@[i as int],
                unit.segment == 0 && unit.base != 0 && unit.base & 0xfff == 0,
                forall|k: int|
                    0 <= k < i ==> {
                        &&& #[trigger] units@[k].segment == 0
                        &&& units@[k].base != 0
                        &&& units@[k].base & 0xfff == 0
                    },
                forall|k: int, l: int|
                    0 <= k < l < i ==> #[trigger] units@[k].base != #[trigger] units@[l].base,
                forall|k: int| 0 <= k < j ==> #[trigger] units@[k].base != unit.base,
            decreases i - j,
        {
            if units[j].base == unit.base {
                return Err(Invalid::Duplicate);
            }
            j += 1;
        }
        proof {
            assert forall|k: int| 0 <= k < i + 1 implies {
                &&& #[trigger] units@[k].segment == 0
                &&& units@[k].base != 0
                &&& units@[k].base & 0xfff == 0
            } by {
                if k == i {
                    assert(units@[k] == unit);
                }
            }
        }
        i += 1;
    }
    if i == 0 {
        return Err(Invalid::NoUnit);
    }
    Ok(())
}

} // verus!
