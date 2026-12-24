// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv takes from the DMAR, and what it requires of the units' registers.

use hv_acpi::dmar::spec::{structures, valid_dmar};
use hv_acpi::sdt::spec::table_at;

use super::*;

verus! {

/// What hv uses of the unit that remapping structure `s` describes, if it's a DRHD.
pub open spec fn unit(s: RemappingStructure) -> Option<Drhd> {
    match s {
        RemappingStructure::Drhd(d) => Some(
            Drhd { base: d.register_base, segment: d.segment, flags: d.flags },
        ),
        _ => None,
    }
}

/// The registers of the unit that remapping structure `s` describes, if it's a DRHD.
pub open spec fn window(s: RemappingStructure) -> Option<Unit> {
    match s {
        RemappingStructure::Drhd(d) => Some(Unit { base: d.register_base, size: d.size }),
        _ => None,
    }
}

/// The memory that remapping structure `s` reports, if it's an RMRR, whose limit is its last byte.
pub open spec fn rmrr(s: RemappingStructure) -> Option<Reserved> {
    match s {
        RemappingStructure::Rmrr(r) => Some(Reserved { base: r.base, last: r.limit }),
        _ => None,
    }
}

/// `units` and `windows` are those of every DRHD among `structures`, and `rmrrs` the memory of
/// every RMRR, each in the structures' order.
pub open spec fn gives(
    structures: Seq<RemappingStructure>,
    units: Seq<Drhd>,
    windows: Seq<Unit>,
    rmrrs: Seq<Reserved>,
) -> bool {
    &&& units == structures.filter_map(|s: RemappingStructure| unit(s))
    &&& windows == structures.filter_map(|s: RemappingStructure| window(s))
    &&& rmrrs == structures.filter_map(|s: RemappingStructure| rmrr(s))
}

/// `dmar` is all that hv uses of the valid DMAR at the start of `bytes`, whose bytes are `t`'s:
/// - its host address width;
/// - the unit of every DRHD, with its registers;
/// - the memory of every RMRR.
///
/// The other structures add nothing here. None is a unit, which only a DRHD represents (§8.3), and
/// none reports memory. Software skips a structure of a type that it doesn't know (§8.2).
pub open spec fn taken(bytes: Seq<u8>, dmar: Dmar) -> bool {
    exists|t: &[u8]|
        {
            &&& table_at(bytes) == Some(t@)
            &&& #[trigger] valid_dmar(t@)
            &&& dmar.haw == t@[36]
            &&& gives(structures(t), dmar.units@, dmar.windows@, dmar.rmrrs@)
        }
}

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
