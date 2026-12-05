// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv requires of the units' registers that it takes from the DMAR.

use super::*;

verus! {

/// `windows[i]` holds the registers of unit `units[i]`.
pub open spec fn paired(units: Seq<Drhd>, windows: Seq<Unit>) -> bool {
    &&& windows.len() == units.len()
    &&& forall|i: int| 0 <= i < windows.len() ==> #[trigger] windows[i].base == units[i].base
}

/// The registers `window` don't run past the end of the address space, and the frames that they
/// touch lie on the entry identity map, which ends at byte `identity_end`.
pub open spec fn on_identity_map(window: Unit, identity_end: u64) -> bool {
    &&& window.valid()
    &&& window.spec_frames().end() <= identity_end / 0x1000
}

/// Each unit's registers lie on the entry identity map, which ends at byte `identity_end`.
pub open spec fn reachable(units: Seq<Drhd>, windows: Seq<Unit>, identity_end: u64) -> bool {
    &&& paired(units, windows)
    &&& forall|i: int|
        0 <= i < windows.len() ==> #[trigger] on_identity_map(windows[i], identity_end)
}

} // verus!
