// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv takes from the firmware's DMAR at boot (docs/architecture/boot.md, "VT-d first"): the
//! remapping units, their registers, and the memory that devices keep using for DMA (the RMRRs),
//! copied out of the table, which hv's page tables don't map. Without a valid DMAR, hv refuses to
//! start, since VT-d is what keeps devices out of its memory. `take` decides that, for hv and for
//! the bare-metal tools that predict hv's refusals, and `Refusal` says why.

use alloc::vec::Vec;
use core::fmt;

#[cfg(verus_only)]
use hv_acpi::dmar::spec::{structures, valid_dmar};
use hv_acpi::dmar::{
    DeviceScope, DeviceScopes, Dmar as Table, RemappingStructure, SCOPE_PCI_ENDPOINT,
};
#[cfg(verus_only)]
use hv_acpi::sdt::spec::table_at;
use hv_mm::table::iommu::{Reserved, Unit};
use vstd::prelude::*;

use crate::drhd::{self, Drhd};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The most units that hv drives: their 4-byte status words share a frame of 4 KiB.
pub const MAX_UNITS: usize = 1024;

/// What hv takes from the DMAR. hv-mm decides which frames the RMRRs and the units' registers
/// touch, and refuses the records that make no sense (`FrameTable::from_platform`).
pub struct Dmar {
    /// The Host Address Width field: the platform's DMA address width, in bits, minus one.
    pub haw: u8,
    /// The remapping units, which `drhd::check` accepted.
    pub units: Vec<Drhd>,
    /// Each unit's registers, in the order of `units`: their base and the DRHD's size field.
    pub windows: Vec<Unit>,
    /// The memory that devices keep using for DMA (the RMRRs): each one's first and last byte.
    pub rmrrs: Vec<Reserved>,
    /// The end of the entry identity map, which reaches the units' registers.
    pub identity_end: u64,
}

/// Why hv refuses the DMAR. Each one is a check of the bare-metal report (docs/bare-metal.md).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The firmware lists no DMAR (`dmar-present`).
    NoDmar,
    /// hv-acpi's parser rejects the DMAR (`dmar-table`).
    Table(hv_acpi::Error),
    /// `drhd::check` rejects the units (`dmar-units`).
    Units(drhd::Invalid),
    /// The DMAR lists more units than hv drives (`dmar-unit-count`).
    TooManyUnits,
    /// The registers of the unit at `base` run past the entry identity map, or past the end of
    /// the address space (`dmar-unit-window`).
    UnitBeyondIdentity { base: u64 },
}

/// Takes the units and the RMRRs from `table`, the firmware's DMAR, if it lists one, and leaves out
/// none (`spec::taken`). The units must pass `drhd::check`, which lets them do without a unit that
/// catches every device if `without_catch_all`, and their registers must lie below `identity_end`,
/// on the entry identity map, where hv brings them up.
pub fn take(table: Option<&[u8]>, identity_end: u64, without_catch_all: bool) -> (r: Result<
    Dmar,
    Refusal,
>)
    ensures
        r matches Ok(dmar) ==> {
            &&& table matches Some(bytes) && spec::taken(bytes@, dmar)
            &&& drhd::spec::valid(dmar.units@)
            &&& without_catch_all || drhd::spec::catch_all(dmar.units@)
            &&& dmar.units@.len() <= MAX_UNITS
            &&& spec::reachable(dmar.units@, dmar.windows@, identity_end)
            &&& dmar.identity_end == identity_end
        },
{
    let bytes = match table {
        Some(bytes) => bytes,
        None => return Err(Refusal::NoDmar),
    };
    let table = match Table::parse(bytes) {
        Ok(table) => table,
        Err(error) => return Err(Refusal::Table(error)),
    };
    let mut units: Vec<Drhd> = Vec::new();
    let mut windows: Vec<Unit> = Vec::new();
    let mut rmrrs: Vec<Reserved> = Vec::new();
    for structure in it: table.structures()
        invariant
            it.seq() == structures(table.spec_table()),
            spec::gives(it.seq().take(it.index()), units@, windows@, rmrrs@),
            spec::paired(units@, windows@),
    {
        proof {
            proofs::lemma_next(it.seq(), it.index(), units@, windows@, rmrrs@);
        }
        match structure {
            RemappingStructure::Drhd(unit) => {
                units.push(
                    Drhd { base: unit.register_base, segment: unit.segment, flags: unit.flags },
                );
                windows.push(Unit { base: unit.register_base, size: unit.size });
            },
            // The limit is the region's last byte.
            RemappingStructure::Rmrr(region) => {
                rmrrs.push(Reserved { base: region.base, last: region.limit });
            },
            _ => {},
        }
    }
    if let Err(invalid) = drhd::check(&units, without_catch_all) {
        return Err(Refusal::Units(invalid));
    }
    if units.len() > MAX_UNITS {
        return Err(Refusal::TooManyUnits);
    }
    let mut i: usize = 0;
    while i < windows.len()
        invariant
            i <= windows@.len(),
            spec::paired(units@, windows@),
            forall|k: int|
                0 <= k < i ==> #[trigger] spec::on_identity_map(windows@[k], identity_end),
        decreases windows.len() - i,
    {
        let window = windows[i];
        let on_map = match window.frames() {
            Some(frames) => frames.start + frames.pages <= identity_end / 0x1000,
            None => false,
        };
        if !on_map {
            return Err(Refusal::UnitBeyondIdentity { base: window.base });
        }
        i += 1;
    }
    proof {
        let all = structures(table.spec_table());
        assert(all.take(all.len() as int) =~= all);
    }
    Ok(Dmar { haw: table.host_address_width(), units, windows, rmrrs, identity_end })
}

/// The register base of the first unit in `table`, the firmware's DMAR, that names the PCI function
/// `function` of bus 0, by its device in bits 7:3 and its function in bits 2:0, as one that it
/// translates (§8.3.1).
pub fn unit_of(table: &[u8], function: u8) -> (r: Option<u64>)
    ensures
        r matches Some(base) ==> spec::names(table@, base, function),
{
    let dmar = match Table::parse(table) {
        Ok(dmar) => dmar,
        Err(_) => return None,
    };
    for structure in it: dmar.structures()
        invariant
            it.seq() == structures(dmar.spec_table()),
            table_at(table@) == Some(dmar.spec_table()@),
            valid_dmar(dmar.spec_table()@),
    {
        if let RemappingStructure::Drhd(unit) = structure {
            let base = unit.register_base;
            if one_is(unit.scopes, function) {
                assert(spec::lists(structures(dmar.spec_table())[it.index()], base, function));
                return Some(base);
            }
        }
    }
    None
}

/// Whether one of `scopes` is the PCI function `function` of bus 0.
fn one_is(scopes: DeviceScopes, function: u8) -> (r: bool)
    ensures
        r ==> exists|j: int|
            0 <= j < scopes.spec_items().len() && spec::is_function(
                #[trigger] scopes.spec_items()[j],
                function,
            ),
{
    let ghost all = scopes.spec_items();
    for scope in it: scopes
        invariant
            it.seq() == all,
    {
        let ghost this = scope;
        if is_function(scope, function) {
            assert(all[it.index()] == this);
            return true;
        }
    }
    false
}

/// Whether device scope `scope` is the PCI function `function` of bus 0.
fn is_function(scope: DeviceScope, function: u8) -> (r: bool)
    ensures
        r == spec::is_function(scope, function),
{
    let ghost hops = scope.path.spec_items();
    let mut path = scope.path;
    match path.next() {
        Some(hop) => {
            let last = path.next().is_none();
            assert(last ==> hops =~= seq![hop]);
            scope.kind == SCOPE_PCI_ENDPOINT && scope.start_bus == 0 && last && hop.device
                == function >> 3 && hop.function == function & 7
        },
        None => false,
    }
}

/// The line that hv logs when it refuses the DMAR, after "hv: error: ", for hv's log and for the
/// bare-metal tools that predict it. Verus has no model of `core::fmt`, so it skips this
/// (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("hv refuses to start: ")?;
        match self {
            Refusal::NoDmar => f.write_str("the firmware lists no DMAR"),
            Refusal::Table(error) => write!(f, "the DMAR: {error:?}"),
            Refusal::Units(invalid) => write!(f, "the DMAR's units: {invalid:?}"),
            Refusal::TooManyUnits => write!(f, "more than {MAX_UNITS} VT-d units"),
            Refusal::UnitBeyondIdentity { base } => {
                write!(f, "the VT-d unit at {base:#x} lies beyond the entry identity map")
            },
        }
    }
}

} // verus!
