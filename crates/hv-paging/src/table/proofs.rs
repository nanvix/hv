// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about page tables.

use vstd::prelude::*;

use hv_hwspec::table::table_index;

use super::spec::*;
use super::*;

verus! {

/// Every index selects one of a table's 512 entries.
pub(super) proof fn lemma_index(va: u64, level: nat)
    ensures
        table_index(va, level) < 512,
{
    let shift = hv_hwspec::table::level_shift(level);
    assert((va >> shift) & 0x1ff < 512) by (bit_vector);
}

/// A table with one table, the root, whose entries are all absent, is a tree that maps nothing.
pub(super) proof fn lemma_new<F: Format, M: TableMem>(t: PageTable<F, M>)
    requires
        t.mem.inv(),
        1 <= t.max_leaf <= 3,
        t.max_leaf <= t.levels <= 5,
        t.max_phys <= MAX_PHYS,
        t.nodes@ == Map::empty().insert(
            t.root,
            Node { level: t.levels as nat, parent: 0, index: 0 },
        ),
        t.mem.contents().dom() == Set::<u64>::empty().insert(t.root),
        t.mem.contents()[t.root].len() == 512,
        t.root % 0x1000 == 0,
        t.root < t.max_phys,
        forall|i: int|
            0 <= i < 512 ==> absent::<F>(#[trigger] t.mem.contents()[t.root][i], t.levels as nat),
    ensures
        t.wf(),
        forall|va: u64| #[trigger] t@(va) is None,
{
    assert(t.nodes@.dom() =~= t.mem.contents().dom());
    assert forall|va: u64| #[trigger] t@(va) is None by {
        lemma_index(va, t.levels as nat);
    }
}

impl<F: Format, M: TableMem> PageTable<F, M> {
    /// The invariant's facts about table `t` and its entry `i`.
    pub(super) proof fn lemma_entry(&self, t: u64, i: int)
        requires
            self.wf(),
            self.nodes@.contains_key(t),
            0 <= i < 512,
        ensures
            self.node_ok(t),
            self.entry_ok(t, i),
    {
    }
}

} // verus!
