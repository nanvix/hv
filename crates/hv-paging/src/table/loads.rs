// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The record of a walk that takes no lock: what it loaded, for the proofs. Other processors may
//! change the tables between two of its loads, so what the walk finds is stated for any tables
//! that hold its whole record, as hv-ept's `child::lookup_in` and `npt::fault::malformed_in` do.

#[cfg(verus_only)]
use hv_hwspec::table::table_index;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::format::{Entry, Format};
#[cfg(verus_only)]
use crate::mem::Load;

verus! {

/// What a walk of 4 levels that takes no lock loaded: one entry per level, from level 4 down, each
/// with the table that holds it ([`given`]).
pub type Loads = Ghost<Seq<(u64, u64)>>;

/// `mem` gave each entry of `loads`, the record of a walk of `va` that takes no lock: one entry per
/// level, from level 4 down, each with the table that holds it. `loads[k]` has the entry that `va`
/// selects at level `4 - k`, so the record can't hold two loads of one level's entry, which another
/// processor may have changed in between.
pub open spec fn given<L: Load>(mem: &L, va: u64, loads: Seq<(u64, u64)>) -> bool {
    &&& loads.len() <= 4
    &&& forall|k: int|
        0 <= k < loads.len() ==> mem.gave(
            (loads[k].0 + 8 * table_index(va, (4 - k) as nat)) as u64,
            #[trigger] loads[k].1,
        )
}

/// Entry `entry` of a table at `level` references the table at `table`.
pub open spec fn references<F: Format>(entry: u64, level: nat, table: u64) -> bool {
    F::interp(entry, level) == (Entry::<F::Attrs>::Table { addr: table })
}

/// The record `loads` starts in the root table at `root`, and goes on in the table that each entry
/// references. Two levels may select the same index, so without this, the record could hold two
/// loads of one entry as two levels' entries. With it, that takes a table that references itself,
/// directly or through others, and hv's tables, which each have one level, never do.
pub open spec fn chained<F: Format>(root: u64, loads: Seq<(u64, u64)>) -> bool {
    &&& loads.len() > 0 ==> loads[0].0 == root
    &&& forall|k: int|
        0 <= k && k + 1 < loads.len() ==> references::<F>(
            #[trigger] loads[k].1,
            (4 - k) as nat,
            loads[k + 1].0,
        )
}

/// A walk of `va` that loads its next level's entry, `entry` of the table at `table`, still has
/// its record ([`given`]).
pub proof fn lemma_given_push<L: Load>(
    mem: &L,
    va: u64,
    loads: Seq<(u64, u64)>,
    table: u64,
    entry: u64,
)
    requires
        given(mem, va, loads),
        loads.len() < 4,
        mem.gave((table + 8 * table_index(va, (4 - loads.len()) as nat)) as u64, entry),
    ensures
        given(mem, va, loads.push((table, entry))),
{
    let all = loads.push((table, entry));
    assert forall|k: int| 0 <= k < all.len() implies mem.gave(
        (all[k].0 + 8 * table_index(va, (4 - k) as nat)) as u64,
        #[trigger] all[k].1,
    ) by {
        if k < loads.len() {
            assert(all[k] == loads[k]);
        }
    }
}

/// A walk that goes on in the table at `table`, which is the root table if it has loaded nothing
/// yet, and otherwise the one that its last entry references, still has a chain for its record
/// ([`chained`]) once it loads an entry there.
pub proof fn lemma_chained_push<F: Format>(
    root: u64,
    loads: Seq<(u64, u64)>,
    table: u64,
    entry: u64,
)
    requires
        chained::<F>(root, loads),
        loads.len() == 0 ==> table == root,
        loads.len() > 0 ==> references::<F>(loads.last().1, (5 - loads.len()) as nat, table),
    ensures
        chained::<F>(root, loads.push((table, entry))),
{
    let all = loads.push((table, entry));
    assert forall|k: int| 0 <= k && k + 1 < all.len() implies references::<F>(
        #[trigger] all[k].1,
        (4 - k) as nat,
        all[k + 1].0,
    ) by {
        assert(all[k] == loads[k]);
        if k + 1 < loads.len() {
            assert(all[k + 1] == loads[k + 1]);
        }
    }
}

} // verus!
