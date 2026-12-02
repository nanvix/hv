// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The meaning of a page table, the walks through its tables, and its invariant.

use vstd::prelude::*;

use hv_hwspec::table::table_index;

use super::*;
use crate::format::{encodable, page_size};

verus! {

/// `entry` is well formed at `level`, and it means `Absent` there.
pub open spec fn absent<F: Format>(entry: u64, level: nat) -> bool {
    F::interp(entry, level) is Absent && F::wf(entry, level)
}

/// The page that maps `va` in the walk that continues in the table at `table`, at `level`.
pub open spec fn walk<F: Format>(
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    va: u64,
) -> Option<Leaf<F::Attrs>>
    decreases level,
{
    if level == 0 {
        None
    } else {
        match F::interp(mem[table][table_index(va, level) as int], level) {
            Entry::Absent => None,
            Entry::Table { addr } => walk::<F>(mem, addr, (level - 1) as nat, va),
            Entry::Page { addr, attrs } => Some(Leaf { addr, level: level as u64, attrs }),
        }
    }
}

impl<F: Format, M: TableMem> View for PageTable<F, M> {
    type V = spec_fn(u64) -> Option<Leaf<F::Attrs>>;

    /// The page that maps each address: the walk from the root.
    open spec fn view(&self) -> Self::V {
        |va: u64| walk::<F>(self.contents(), self.spec_root(), self.spec_levels() as nat, va)
    }
}

impl<F: Format, M: TableMem> PageTable<F, M> {
    /// The frames that hold the tables, with their entries.
    pub open(super) spec fn contents(&self) -> Map<u64, Seq<u64>> {
        self.mem.contents()
    }

    pub open(super) spec fn spec_root(&self) -> u64 {
        self.root
    }

    pub open(super) spec fn spec_levels(&self) -> u64 {
        self.levels
    }

    pub open(super) spec fn spec_max_leaf(&self) -> u64 {
        self.max_leaf
    }

    pub open(super) spec fn spec_max_phys(&self) -> u64 {
        self.max_phys
    }

    /// The frames that hold the tables.
    pub open(super) spec fn frames(&self) -> Set<u64> {
        self.contents().dom()
    }

    /// `t` is a table of the tree, at `level`.
    pub open(super) spec fn has_node(&self, t: u64, level: nat) -> bool {
        self.nodes@.contains_key(t) && self.nodes@[t].level == level
    }

    /// Table `t` is in the memory, at an aligned address below `max_phys`, and it is the root or
    /// the table that its parent entry references.
    pub open(super) spec fn node_ok(&self, t: u64) -> bool {
        let node = self.nodes@[t];
        &&& self.contents().contains_key(t)
        &&& self.contents()[t].len() == 512
        &&& t % 0x1000 == 0
        &&& t < self.max_phys
        &&& 1 <= node.level <= self.levels
        &&& t != self.root ==> {
            &&& self.nodes@.contains_key(node.parent)
            &&& self.nodes@[node.parent].level == node.level + 1
            &&& node.index < 512
            &&& F::interp(self.contents()[node.parent][node.index as int], node.level + 1)
                == Entry::Table { addr: t }
        }
    }

    /// Entry `i` of table `t` is well formed, and it is absent, references a table one level
    /// down that records it as its parent entry, or maps a page that lies below `max_phys`, at a
    /// level that may hold pages.
    pub open(super) spec fn entry_ok(&self, t: u64, i: int) -> bool {
        let level = self.nodes@[t].level;
        let entry = self.contents()[t][i];
        &&& F::wf(entry, level)
        &&& encodable::<F>(F::interp(entry, level), level)
        &&& match F::interp(entry, level) {
            Entry::Absent => true,
            Entry::Table { addr } => {
                &&& self.has_node(addr, (level - 1) as nat)
                &&& self.nodes@[addr].parent == t
                &&& self.nodes@[addr].index == i
            },
            Entry::Page { addr, .. } => {
                level <= self.max_leaf && addr + page_size(level) <= self.max_phys
            },
        }
    }

    /// The invariant: the memory holds exactly the tables of a tree under the root, with
    /// well-formed entries.
    pub open(super) spec fn wf(&self) -> bool {
        &&& self.mem.inv()
        &&& 1 <= self.max_leaf <= 3
        &&& self.max_leaf <= self.levels <= 5
        &&& self.max_phys <= MAX_PHYS
        &&& self.has_node(self.root, self.levels as nat)
        &&& self.contents().dom() == self.nodes@.dom()
        &&& forall|t: u64| #[trigger] self.nodes@.contains_key(t) ==> self.node_ok(t)
        &&& forall|t: u64, i: int|
            self.nodes@.contains_key(t) && 0 <= i < 512 ==> #[trigger] self.entry_ok(t, i)
    }
}

} // verus!
