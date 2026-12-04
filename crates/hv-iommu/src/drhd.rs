// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The remapping units that the DMAR's DRHD structures describe (§8.3), which hv drives. The
//! boot path parses the DMAR (hv-acpi) and hands the DRHDs here, so that hv takes over every
//! unit with valid, distinct register pages on the PCI segment that it supports, one of which
//! catches every device that the others' device scopes don't list.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// DRHD flags bit 0, INCLUDE_PCI_ALL: the unit translates every PCI device on its segment that no
/// other unit's device scope lists.
pub const INCLUDE_PCI_ALL: u8 = 1 << 0;

/// What hv uses of a DRHD structure: the unit's register base, its PCI segment, and its flags.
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
    /// No unit has INCLUDE_PCI_ALL set, so a device that no unit's device scope lists would do
    /// DMA without translation.
    NoCatchAll,
}

/// Checks the units that the DMAR describes. They must include one with INCLUDE_PCI_ALL set,
/// unless `without_catch_all`, an unsafe setting for development platforms such as QEMU, whose
/// DMAR lists every device explicitly.
pub fn check(units: &[Drhd], without_catch_all: bool) -> (r: Result<(), Invalid>)
    ensures
        r is Ok <==> spec::valid(units@) && (without_catch_all || spec::catch_all(units@)),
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
    if !without_catch_all && !has_catch_all(units) {
        return Err(Invalid::NoCatchAll);
    }
    Ok(())
}

/// Whether one of `units` has INCLUDE_PCI_ALL set.
fn has_catch_all(units: &[Drhd]) -> (r: bool)
    ensures
        r == spec::catch_all(units@),
{
    let mut i: usize = 0;
    while i < units.len()
        invariant
            i <= units.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] units@[k].flags & INCLUDE_PCI_ALL == 0,
        decreases units.len() - i,
    {
        if units[i].flags & INCLUDE_PCI_ALL != 0 {
            proof {
                assert(units@[i as int].flags & INCLUDE_PCI_ALL != 0);
            }
            return true;
        }
        i += 1;
    }
    false
}

} // verus!
