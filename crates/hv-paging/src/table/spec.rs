// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The meaning of a page table, the walks through its tables, and its invariant.

use vstd::prelude::*;

use hv_hwspec::addr::PhysMem;
use hv_hwspec::table::table_index;

use super::*;
use crate::format::{encodable, page_size};

verus! {

/// Whether physical memory `pm`, as hardware reads it, holds the entries of the tables in `mem`:
/// entry `i` of the table at `t` is the 8 bytes at `t + 8 * i`.
pub open spec fn agrees(pm: PhysMem, mem: Map<u64, Seq<u64>>) -> bool {
    forall|t: u64, i: u64|
        #![trigger mem[t][i as int]]
        mem.contains_key(t) && i < 512 ==> pm(t | (i << 3)) == mem[t][i as int]
}

/// The bits of `v` that the walks of a 4-level table read: 47:0.
pub open spec fn low(v: u64) -> nat {
    (v & 0xffff_ffff_ffff) as nat
}

/// Whether `leaf`, the page that maps `v`, translates it to the physical address `pa`, with
/// `attrs`.
pub open spec fn translates<A>(leaf: Option<Leaf<A>>, v: u64, pa: int, attrs: A) -> bool {
    &&& leaf is Some
    &&& leaf->0.attrs == attrs
    &&& leaf->0.addr + v as nat % page_size(leaf->0.level as nat) == pa
}

/// Whether `leaf` is a page that a table whose pages lie at levels up to `max_leaf` and below
/// `max_phys` can hold: at such a level, aligned to its size, below `max_phys`, and with valid
/// attributes.
pub open spec fn page_ok<F: Format>(leaf: Leaf<F::Attrs>, max_leaf: nat, max_phys: u64) -> bool {
    &&& 1 <= leaf.level <= max_leaf
    &&& leaf.addr as nat % page_size(leaf.level as nat) == 0
    &&& leaf.addr + page_size(leaf.level as nat) <= max_phys
    &&& F::attrs_wf(leaf.attrs)
}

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

/// The page that `entry` maps at `level`, if it maps one.
pub open spec fn leaf_of<F: Format>(entry: u64, level: nat) -> Option<Leaf<F::Attrs>> {
    match F::interp(entry, level) {
        Entry::Page { addr, attrs } => Some(Leaf { addr, level: level as u64, attrs }),
        _ => None,
    }
}

/// Whether the walk of `va` that continues in the table at `table`, at `level`, reads only
/// tables that `mem` holds, at aligned addresses below `max_phys`, and only well-formed entries:
/// references to tables, and pages at levels up to `max_leaf` that lie below `max_phys`. A format
/// proves its refinement against hardware's walk from this.
pub open spec fn walk_wf<F: Format>(
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    va: u64,
    max_leaf: nat,
    max_phys: u64,
) -> bool
    decreases level,
{
    if level == 0 {
        false
    } else {
        let entry = mem[table][table_index(va, level) as int];
        &&& mem.contains_key(table)
        &&& mem[table].len() == 512
        &&& table % 0x1000 == 0
        &&& table < max_phys
        &&& F::wf(entry, level)
        &&& encodable::<F>(F::interp(entry, level), level)
        &&& match F::interp(entry, level) {
            Entry::Absent => true,
            Entry::Table { addr } => walk_wf::<F>(
                mem,
                addr,
                (level - 1) as nat,
                va,
                max_leaf,
                max_phys,
            ),
            Entry::Page { addr, .. } => level <= max_leaf && addr + page_size(level) <= max_phys,
        }
    }
}

/// Whether `v` and `va` select the same entries at `level` and at every level above it, up to
/// `levels`: whether a page that an entry at `level` maps contains both or neither.
pub open spec fn same_page(v: u64, va: u64, level: nat, levels: nat) -> bool {
    forall|l: nat| level <= l <= levels ==> #[trigger] table_index(v, l) == table_index(va, l)
}

/// `va` with index `i` at `level`: the address that selects entry `i` in a table at `level`, and
/// the same entries as `va` at the other levels.
pub open spec fn with_index(va: u64, level: nat, i: u64) -> u64 {
    let shift = hv_hwspec::table::level_shift(level);
    (va & !(0x1ffu64 << shift)) | (i << shift)
}

/// Whether the walk of `va` that continues in the table at `table`, at `level`, reaches the table
/// at `target`.
pub open spec fn visits<F: Format>(
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    va: u64,
    target: u64,
) -> bool
    decreases level,
{
    if level == 0 {
        false
    } else if table == target {
        true
    } else {
        match F::interp(mem[table][table_index(va, level) as int], level) {
            Entry::Table { addr } => visits::<F>(mem, addr, (level - 1) as nat, va, target),
            _ => false,
        }
    }
}

/// Whether every entry that the walk of `va` reads in `old`, from the table at `table` at
/// `level`, and that references a table, is in `new` too: the tables that `old` links on that
/// walk stay linked the same way, so a cached copy of such an entry still leads to them.
pub open spec fn keeps_tables<F: Format>(
    old: Map<u64, Seq<u64>>,
    new: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    va: u64,
) -> bool
    decreases level,
{
    if level == 0 {
        true
    } else {
        let i = table_index(va, level) as int;
        match F::interp(old[table][i], level) {
            Entry::Table { addr } => {
                &&& new.contains_key(table)
                &&& new[table][i] == old[table][i]
                &&& keeps_tables::<F>(old, new, addr, (level - 1) as nat, va)
            },
            _ => true,
        }
    }
}

/// Whether history `new` extends history `old` with memories that each hold the frames of `kept`
/// with their entries, and then `last`. Hardware that walks the tables while they change from
/// `kept` to `last` reads `kept`'s tables, as other frames that the memories gained aren't linked
/// yet, until one write leaves `last`.
pub open spec fn steps(
    old: Seq<Map<u64, Seq<u64>>>,
    new: Seq<Map<u64, Seq<u64>>>,
    kept: Map<u64, Seq<u64>>,
    last: Map<u64, Seq<u64>>,
) -> bool {
    &&& old.len() < new.len()
    &&& new.subrange(0, old.len() as int) == old
    &&& new.last() == last
    &&& forall|k: int| old.len() <= k < new.len() - 1 ==> kept.submap_of(#[trigger] new[k])
}

/// Whether history `new` extends history `old` with memories that each translate every address,
/// by a walk from `root` through `levels` levels, as `view` does, and then `last`. Hardware that
/// walks the tables while they change into `last` finds what they translated before, until one
/// write leaves `last`.
pub open spec fn walk_steps<F: Format>(
    old: Seq<Map<u64, Seq<u64>>>,
    new: Seq<Map<u64, Seq<u64>>>,
    root: u64,
    levels: nat,
    view: spec_fn(u64) -> Option<Leaf<F::Attrs>>,
    last: Map<u64, Seq<u64>>,
) -> bool {
    &&& old.len() < new.len()
    &&& new.subrange(0, old.len() as int) == old
    &&& new.last() == last
    &&& forall|k: int, va: u64|
        old.len() <= k < new.len() - 1 ==> #[trigger] walk::<F>(new[k], root, levels, va) == view(
            va,
        )
}

/// Whether every entry of the table at `t` is absent at `level` in `mem`.
pub open spec fn empty_table<F: Format>(mem: Map<u64, Seq<u64>>, t: u64, level: nat) -> bool {
    forall|j: int| 0 <= j < 512 ==> #[trigger] F::interp(mem[t][j], level) is Absent
}

/// Whether no walk from the root at `root`, through `levels` levels, reaches the table at `t` in
/// `mem`.
pub open spec fn unvisited<F: Format>(
    mem: Map<u64, Seq<u64>>,
    root: u64,
    levels: nat,
    t: u64,
) -> bool {
    forall|va: u64| !#[trigger] visits::<F>(mem, root, levels, va, t)
}

/// Whether the change from memory `k` of history `h` to memory `k + 1` drops the table at `t`: a
/// walk from `root`, through `levels` levels, reaches it in memory `k`, and none does in memory
/// `k + 1`.
pub open spec fn dropped<F: Format>(
    h: Seq<Map<u64, Seq<u64>>>,
    k: int,
    root: u64,
    levels: nat,
    t: u64,
) -> bool {
    &&& exists|va: u64| #[trigger] visits::<F>(h[k], root, levels, va, t)
    &&& unvisited::<F>(h[k + 1], root, levels, t)
}

/// Whether every entry that the walk of `va` reads in `old`, from the table at `table` at
/// `level`, and that references a table, is in `new` too, unless the table that it references
/// is empty in `old`, stays in `new` as it was, and no walk from `root` reaches it in `new`. A
/// processor that cached such an entry from `old` finds the same tables through it in `new`, or
/// a table that maps nothing and that nothing links anymore.
pub open spec fn keeps_or_drops<F: Format>(
    old: Map<u64, Seq<u64>>,
    new: Map<u64, Seq<u64>>,
    root: u64,
    levels: nat,
    table: u64,
    level: nat,
    va: u64,
) -> bool
    decreases level,
{
    if level == 0 {
        true
    } else {
        let i = table_index(va, level) as int;
        match F::interp(old[table][i], level) {
            Entry::Table { addr } => {
                ||| {
                    &&& new.contains_key(table)
                    &&& new[table][i] == old[table][i]
                    &&& keeps_or_drops::<F>(old, new, root, levels, addr, (level - 1) as nat, va)
                }
                ||| {
                    &&& empty_table::<F>(old, addr, (level - 1) as nat)
                    &&& new.contains_key(addr)
                    &&& new[addr] == old[addr]
                    &&& unvisited::<F>(new, root, levels, addr)
                }
            },
            _ => true,
        }
    }
}

/// Whether the change from memory `k` of history `h` to memory `k + 1`, of a table whose walks
/// start at `root`, keeps what hardware that walks the tables relies on (O1):
/// - the walks of the new memory read only well-formed entries of tables in it;
/// - every entry that a walk of the old memory reads and that references a table stays, unless
///   the change drops that table: it's empty, it stays as it was, and no walk reaches it anymore;
/// - a dropped table leaves the memory with the next change, so nothing writes or links it again
///   until another frame-allocating change takes its frame.
///
/// It's opaque, as [`disciplined`] is.
#[verifier::opaque]
pub open spec fn step_ok<F: Format>(
    h: Seq<Map<u64, Seq<u64>>>,
    k: int,
    root: u64,
    levels: nat,
    max_leaf: nat,
    max_phys: u64,
) -> bool {
    &&& forall|va: u64| #[trigger] walk_wf::<F>(h[k + 1], root, levels, va, max_leaf, max_phys)
    &&& forall|va: u64| #[trigger]
        keeps_or_drops::<F>(h[k], h[k + 1], root, levels, root, levels, va)
    &&& forall|va: u64, t: u64| #[trigger]
        visits::<F>(h[k], root, levels, va, t) && unvisited::<F>(h[k + 1], root, levels, t) ==> k
            + 2 < h.len() && h[k + 2] == h[k + 1].remove(t)
}

/// Whether the memories of history `h` from `s` on follow one another as a page table's changes
/// make them, for hardware that walks the tables meanwhile, reading each level at its own time or
/// from entries that it cached (O1): the walks of memory `s` read only well-formed entries, and
/// each change from there keeps what [`step_ok`] says. It's opaque, so that the contracts that
/// state it don't burden the proofs of the changes; the lemmas reveal it.
#[verifier::opaque]
pub open spec fn disciplined<F: Format>(
    h: Seq<Map<u64, Seq<u64>>>,
    s: int,
    root: u64,
    levels: nat,
    max_leaf: nat,
    max_phys: u64,
) -> bool {
    &&& 0 <= s < h.len()
    &&& forall|va: u64| #[trigger] walk_wf::<F>(h[s], root, levels, va, max_leaf, max_phys)
    &&& forall|k: int|
        s <= k < h.len() - 1 ==> #[trigger] step_ok::<F>(h, k, root, levels, max_leaf, max_phys)
}

/// Whether the memories of history `h` from `s` on only lose frames: each holds only frames that
/// the one before it holds. Changes that take no frame for a table, such as unmaps and changes of
/// rights, go through such memories. So once one of them gives up a table that it dropped, no
/// later one holds it, links it or writes it, until a change that takes frames does.
pub open spec fn shrinking(h: Seq<Map<u64, Seq<u64>>>, s: int) -> bool {
    &&& 0 <= s < h.len()
    &&& forall|k: int| s <= k < h.len() - 1 ==> h[k + 1].dom() <= #[trigger] h[k].dom()
}

/// Whether the memories of history `h` from `s` on only gain frames: each holds every frame that
/// the one before it holds. Changes that give no table up, such as maps, splits and changes of one
/// entry, go through such memories. A change that drops a table gives it up next (`step_ok`), so
/// they drop none.
pub open spec fn growing(h: Seq<Map<u64, Seq<u64>>>, s: int) -> bool {
    &&& 0 <= s < h.len()
    &&& forall|k: int| s <= k < h.len() - 1 ==> #[trigger] h[k].dom() <= h[k + 1].dom()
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

    /// What the memory held after each change so far, in order ([`TableMem::history`]).
    pub open(super) spec fn history(&self) -> Seq<Map<u64, Seq<u64>>> {
        self.mem.history()
    }

    /// Whether the history ends with what the memory holds now: its last memory is the current one.
    pub open spec fn synced(&self) -> bool {
        &&& 0 < self.history().len()
        &&& self.history().last() == self.contents()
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

    /// `self` has the same root, levels, and bounds as `other`.
    pub open spec fn same_shape(&self, other: &Self) -> bool {
        &&& self.spec_root() == other.spec_root()
        &&& self.spec_levels() == other.spec_levels()
        &&& self.spec_max_leaf() == other.spec_max_leaf()
        &&& self.spec_max_phys() == other.spec_max_phys()
    }

    /// `t` is a table of the tree, at `level`.
    pub open(super) spec fn has_node(&self, t: u64, level: nat) -> bool {
        self.nodes@.contains_key(t) && self.nodes@[t].level == level
    }

    /// The walk of `va` from the root uses entry `i` of table `t`.
    pub open(super) spec fn uses(&self, va: u64, t: u64, i: int) -> bool {
        &&& visits::<F>(self.contents(), self.root, self.levels as nat, va, t)
        &&& table_index(va, self.nodes@[t].level) == i
    }

    /// Table `t`, at `level`, holds the slot of `va` at `level`: the walk of `va` uses its entry,
    /// which is absent.
    pub open(super) spec fn slot_at(&self, va: u64, level: nat, t: u64) -> bool {
        &&& self.has_node(t, level)
        &&& self.uses(va, t, table_index(va, level) as int)
        &&& F::interp(self.contents()[t][table_index(va, level) as int], level) is Absent
    }

    /// Whether the walk of `va` reaches an absent entry at `level`, through tables only: a page at
    /// `level` can go there without new tables. Unmapping a page leaves its slot, and only mapping
    /// a page takes it.
    pub open(super) spec fn slot(&self, va: u64, level: nat) -> bool {
        exists|t: u64| #[trigger] self.slot_at(va, level, t)
    }

    /// Whether every entry of table `t` is absent.
    pub open(super) spec fn empty(&self, t: u64) -> bool {
        forall|i: int|
            0 <= i < 512 ==> #[trigger] F::interp(
                self.contents()[t][i],
                self.nodes@[t].level,
            ) is Absent
    }

    /// Whether no table but the root is empty: the tree holds only tables that map something.
    pub open(super) spec fn pruned(&self) -> bool {
        forall|t: u64| #[trigger] self.nodes@.contains_key(t) && t != self.root ==> !self.empty(t)
    }

    /// Whether every empty table but the root is on the walk of `va`, where `prune` removes them.
    pub open(super) spec fn pruned_but(&self, va: u64) -> bool {
        forall|t: u64| #[trigger]
            self.nodes@.contains_key(t) && t != self.root && self.empty(t) ==> visits::<F>(
                self.contents(),
                self.root,
                self.levels as nat,
                va,
                t,
            )
    }

    /// `new` holds every table of the tree that has an entry that references a table, with that
    /// entry.
    pub open(super) spec fn keeps_links(&self, new: Map<u64, Seq<u64>>) -> bool {
        forall|t: u64, i: int|
            self.nodes@.contains_key(t) && 0 <= i < 512 && F::interp(
                #[trigger] self.contents()[t][i],
                self.nodes@[t].level,
            ) is Table ==> new.contains_key(t) && new[t][i] == self.contents()[t][i]
    }

    /// `entry` may be an entry at `level` that references no table: it's well formed and
    /// encodable, and if it maps a page, the page lies below `max_phys`, at a level that may hold
    /// pages.
    pub open(super) spec fn leaf_ok(&self, entry: u64, level: nat) -> bool {
        &&& F::wf(entry, level)
        &&& encodable::<F>(F::interp(entry, level), level)
        &&& match F::interp(entry, level) {
            Entry::Absent => true,
            Entry::Table { .. } => false,
            Entry::Page { addr, .. } => {
                level <= self.max_leaf && addr + page_size(level) <= self.max_phys
            },
        }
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

impl Reserve {
    /// The frames that the reserve holds, in the order that it took them.
    pub(super) open spec fn held(&self) -> Seq<u64> {
        self.frames@.subrange(0, self.len as int)
    }
}

} // verus!
