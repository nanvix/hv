// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv requires of the units that the DMAR describes.

use super::*;

verus! {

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

/// A unit catches every PCI device that no unit's device scope lists: it has INCLUDE_PCI_ALL set
/// (§8.3). Without one, such a device does DMA without translation.
pub open spec fn catch_all(units: Seq<Drhd>) -> bool {
    exists|i: int| 0 <= i < units.len() && #[trigger] units[i].flags & INCLUDE_PCI_ALL != 0
}

} // verus!
