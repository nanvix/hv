// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How what hv takes from the DMAR grows with each remapping structure.

use super::spec::*;
use super::*;

verus! {

/// Structure `i` adds what it describes, if anything, to what the ones before it give.
pub(super) proof fn lemma_next(
    structures: Seq<RemappingStructure>,
    i: int,
    units: Seq<Drhd>,
    windows: Seq<Unit>,
    rmrrs: Seq<Reserved>,
)
    requires
        0 <= i < structures.len(),
        gives(structures.take(i), units, windows, rmrrs),
    ensures
        gives(
            structures.take(i + 1),
            match unit(structures[i]) {
                Some(unit) => units.push(unit),
                None => units,
            },
            match window(structures[i]) {
                Some(window) => windows.push(window),
                None => windows,
            },
            match rmrr(structures[i]) {
                Some(rmrr) => rmrrs.push(rmrr),
                None => rmrrs,
            },
        ),
{
    assert(structures.take(i + 1).drop_last() =~= structures.take(i));
    assert forall|unit: Drhd| #[trigger] units.push(unit) == units + seq![unit] by {
        assert(units.push(unit) =~= units + seq![unit]);
    }
    assert forall|window: Unit| #[trigger] windows.push(window) == windows + seq![window] by {
        assert(windows.push(window) =~= windows + seq![window]);
    }
    assert forall|rmrr: Reserved| #[trigger] rmrrs.push(rmrr) == rmrrs + seq![rmrr] by {
        assert(rmrrs.push(rmrr) =~= rmrrs + seq![rmrr]);
    }
}

} // verus!
