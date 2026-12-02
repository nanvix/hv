// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about page tables.

use vstd::prelude::*;

use hv_hwspec::table::table_index;

use super::spec::*;
use super::*;
use crate::format::{encodable, page_size};

verus! {

/// Every index selects one of a table's 512 entries.
pub proof fn lemma_index(va: u64, level: nat)
    ensures
        table_index(va, level) < 512,
{
    let shift = hv_hwspec::table::level_shift(level);
    assert((va >> shift) & 0x1ff < 512) by (bit_vector);
}

/// A walk from a table at `level` finds pages at `level` or below.
pub(super) proof fn lemma_walk_level<F: Format>(
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    va: u64,
)
    requires
        level <= 5,
        walk::<F>(mem, table, level, va) is Some,
    ensures
        1 <= walk::<F>(mem, table, level, va)->0.level <= level,
    decreases level,
{
    if let Entry::Table { addr } = F::interp(mem[table][table_index(va, level) as int], level) {
        lemma_walk_level::<F>(mem, addr, (level - 1) as nat, va);
    }
}

/// A walk that reads only well-formed entries finds only pages that the table can hold.
pub proof fn lemma_walk_leaf<F: Format>(
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    va: u64,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<F>(mem, table, level, va, max_leaf, max_phys),
    ensures
        walk::<F>(mem, table, level, va) matches Some(leaf) ==> page_ok::<F>(
            leaf,
            max_leaf,
            max_phys,
        ),
    decreases level,
{
    if level > 0 {
        let entry = mem[table][table_index(va, level) as int];
        if let Entry::Table { addr } = F::interp(entry, level) {
            lemma_walk_leaf::<F>(mem, addr, (level - 1) as nat, va, max_leaf, max_phys);
        }
    }
}

/// The 512 pages one level down that cover an aligned page are aligned, and they lie in it.
pub(super) proof fn lemma_sub_page(addr: nat, level: nat, j: int)
    requires
        2 <= level <= 3,
        addr % page_size(level) == 0,
        0 <= j < 512,
    ensures
        (addr + j * page_size((level - 1) as nat)) % (page_size((level - 1) as nat) as int) == 0,
        addr + j * page_size((level - 1) as nat) + page_size((level - 1) as nat) <= addr
            + page_size(level),
{
    if level == 2 {
        assert((addr + j * 0x1000) % 0x1000 == 0) by (nonlinear_arith)
            requires
                addr % 0x20_0000 == 0,
        ;
    } else {
        assert((addr + j * 0x20_0000) % 0x20_0000 == 0) by (nonlinear_arith)
            requires
                addr % 0x4000_0000 == 0,
        ;
    }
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

    /// The walk of `va` from table `t`, at `level`, reads only well-formed entries of tables in
    /// the memory.
    proof fn lemma_walk_wf_from(&self, t: u64, level: nat, va: u64)
        requires
            self.wf(),
            self.has_node(t, level),
        ensures
            walk_wf::<F>(self.contents(), t, level, va, self.max_leaf as nat, self.max_phys),
        decreases level,
    {
        let i = table_index(va, level) as int;
        lemma_index(va, level);
        self.lemma_entry(t, i);
        if let Entry::Table { addr } = F::interp(self.contents()[t][i], level) {
            self.lemma_walk_wf_from(addr, (level - 1) as nat, va);
        }
    }

    /// The walk of every address reads only well-formed entries of tables in the memory.
    pub proof fn lemma_walk_wf(&self, va: u64)
        requires
            self.wf(),
        ensures
            walk_wf::<F>(
                self.contents(),
                self.spec_root(),
                self.spec_levels() as nat,
                va,
                self.spec_max_leaf() as nat,
                self.spec_max_phys(),
            ),
    {
        self.lemma_walk_wf_from(self.root, self.levels as nat, va);
    }

    /// Every page in the view is one that the table can hold.
    pub proof fn lemma_leaf(&self, va: u64)
        requires
            self.wf(),
        ensures
            self@(va) matches Some(leaf) ==> page_ok::<F>(
                leaf,
                self.spec_max_leaf() as nat,
                self.spec_max_phys(),
            ),
    {
        self.lemma_walk_wf(va);
        lemma_walk_leaf::<F>(
            self.contents(),
            self.root,
            self.levels as nat,
            va,
            self.max_leaf as nat,
            self.max_phys,
        );
    }

    /// A walk from table `s`, at `ls`, reaches only tables of the tree at `ls` or below, and at
    /// `ls` only `s`.
    pub(super) proof fn lemma_visits_level(&self, s: u64, ls: nat, va: u64, t: u64)
        requires
            self.wf(),
            self.has_node(s, ls),
            visits::<F>(self.contents(), s, ls, va, t),
        ensures
            self.nodes@.contains_key(t),
            self.nodes@[t].level <= ls,
            self.nodes@[t].level == ls ==> s == t,
        decreases ls,
    {
        if s != t {
            let i = table_index(va, ls) as int;
            lemma_index(va, ls);
            self.lemma_entry(s, i);
            if let Entry::Table { addr } = F::interp(self.contents()[s][i], ls) {
                self.lemma_visits_level(addr, (ls - 1) as nat, va, t);
            }
        }
    }

    /// A walk from table `s` that reaches table `t` finds what the walk from `t` finds.
    pub(super) proof fn lemma_walk_visits(&self, s: u64, ls: nat, va: u64, t: u64)
        requires
            self.wf(),
            self.has_node(s, ls),
            visits::<F>(self.contents(), s, ls, va, t),
        ensures
            walk::<F>(self.contents(), s, ls, va) == walk::<F>(
                self.contents(),
                t,
                self.nodes@[t].level,
                va,
            ),
        decreases ls,
    {
        if s != t {
            let i = table_index(va, ls) as int;
            lemma_index(va, ls);
            self.lemma_entry(s, i);
            if let Entry::Table { addr } = F::interp(self.contents()[s][i], ls) {
                self.lemma_walk_visits(addr, (ls - 1) as nat, va, t);
            }
        }
    }

    /// A walk from table `s` that reaches table `t`, whose entry for `va` references table `a`,
    /// reaches `a`.
    pub(super) proof fn lemma_visits_next(&self, s: u64, ls: nat, va: u64, t: u64, a: u64)
        requires
            self.wf(),
            self.has_node(s, ls),
            visits::<F>(self.contents(), s, ls, va, t),
            F::interp(
                self.contents()[t][table_index(va, self.nodes@[t].level) as int],
                self.nodes@[t].level,
            ) == (Entry::Table::<F::Attrs> { addr: a }),
        ensures
            visits::<F>(self.contents(), s, ls, va, a),
        decreases ls,
    {
        let i = table_index(va, ls) as int;
        lemma_index(va, ls);
        self.lemma_entry(s, i);
        if s == t {
            assert(visits::<F>(self.contents(), a, (ls - 1) as nat, va, a));
        } else if let Entry::Table { addr } = F::interp(self.contents()[s][i], ls) {
            self.lemma_visits_next(addr, (ls - 1) as nat, va, t, a);
        }
    }

    /// A walk from table `s` that reaches table `t` reaches it in `mem` too, if `mem` holds the
    /// same entries in every other table of the tree.
    pub(super) proof fn lemma_visits_frame(
        &self,
        mem: Map<u64, Seq<u64>>,
        s: u64,
        ls: nat,
        va: u64,
        t: u64,
    )
        requires
            self.wf(),
            self.has_node(s, ls),
            visits::<F>(self.contents(), s, ls, va, t),
            forall|x: u64| #[trigger]
                self.nodes@.contains_key(x) && x != t ==> mem[x] == self.contents()[x],
        ensures
            visits::<F>(mem, s, ls, va, t),
        decreases ls,
    {
        if s != t {
            let i = table_index(va, ls) as int;
            lemma_index(va, ls);
            self.lemma_entry(s, i);
            if let Entry::Table { addr } = F::interp(self.contents()[s][i], ls) {
                self.lemma_visits_frame(mem, addr, (ls - 1) as nat, va, t);
            }
        }
    }

    /// A walk from table `s` finds the same in `mem`, if `mem` holds the same entries in every
    /// table of the tree but maybe entry `i` of table `t`, and the walk doesn't use that entry.
    pub(super) proof fn lemma_walk_update(
        &self,
        mem: Map<u64, Seq<u64>>,
        t: u64,
        i: int,
        s: u64,
        ls: nat,
        va: u64,
    )
        requires
            self.wf(),
            self.has_node(s, ls),
            self.nodes@.contains_key(t),
            forall|x: u64| #[trigger]
                self.nodes@.contains_key(x) && x != t ==> mem[x] == self.contents()[x],
            forall|j: int| 0 <= j < 512 && j != i ==> #[trigger] mem[t][j] == self.contents()[t][j],
            !(visits::<F>(self.contents(), s, ls, va, t) && table_index(va, self.nodes@[t].level)
                == i),
        ensures
            walk::<F>(mem, s, ls, va) == walk::<F>(self.contents(), s, ls, va),
        decreases ls,
    {
        let j = table_index(va, ls) as int;
        lemma_index(va, ls);
        self.lemma_entry(s, j);
        assert(mem[s][j] == self.contents()[s][j]);
        if let Entry::Table { addr } = F::interp(self.contents()[s][j], ls) {
            self.lemma_walk_update(mem, t, i, addr, (ls - 1) as nat, va);
        }
    }

    /// A walk from table `s` that reaches table `t`, other than `s`, reaches `t`'s parent and
    /// uses `t`'s parent entry there.
    pub(super) proof fn lemma_visits_parent(&self, s: u64, ls: nat, v: u64, t: u64)
        requires
            self.wf(),
            self.has_node(s, ls),
            visits::<F>(self.contents(), s, ls, v, t),
            s != t,
        ensures
            visits::<F>(self.contents(), s, ls, v, self.nodes@[t].parent),
            table_index(v, self.nodes@[t].level + 1) == self.nodes@[t].index,
        decreases ls,
    {
        let i = table_index(v, ls) as int;
        lemma_index(v, ls);
        self.lemma_entry(s, i);
        if let Entry::Table { addr } = F::interp(self.contents()[s][i], ls) {
            if addr != t {
                self.lemma_visits_parent(addr, (ls - 1) as nat, v, t);
            }
        }
    }

    /// The walks of `v` and `va` from the root select the same entries above table `t`'s level,
    /// if both reach `t`.
    pub(super) proof fn lemma_visits_same_page(&self, v: u64, va: u64, t: u64)
        requires
            self.wf(),
            visits::<F>(self.contents(), self.root, self.levels as nat, v, t),
            visits::<F>(self.contents(), self.root, self.levels as nat, va, t),
        ensures
            same_page(v, va, self.nodes@[t].level + 1, self.levels as nat),
        decreases self.levels - self.nodes@[t].level,
    {
        self.lemma_visits_level(self.root, self.levels as nat, v, t);
        assert(self.node_ok(t));
        if t != self.root {
            let level = self.nodes@[t].level;
            let p = self.nodes@[t].parent;
            self.lemma_visits_parent(self.root, self.levels as nat, v, t);
            self.lemma_visits_parent(self.root, self.levels as nat, va, t);
            self.lemma_visits_same_page(v, va, p);
            assert forall|l: nat| level + 1 <= l <= self.levels implies #[trigger] table_index(v, l)
                == table_index(va, l) by {
                if l > level + 1 {
                    assert(table_index(v, l) == table_index(va, l));
                }
            }
        }
    }

    /// A walk of `v` from table `s` reaches table `t`, if the walk of `va` does and `v` selects
    /// the same entries as `va` above `t`'s level.
    pub(super) proof fn lemma_same_page_visits(&self, s: u64, ls: nat, va: u64, v: u64, t: u64)
        requires
            self.wf(),
            self.has_node(s, ls),
            visits::<F>(self.contents(), s, ls, va, t),
            same_page(v, va, self.nodes@[t].level + 1, ls),
        ensures
            visits::<F>(self.contents(), s, ls, v, t),
        decreases ls,
    {
        if s != t {
            self.lemma_visits_level(s, ls, va, t);
            let i = table_index(va, ls) as int;
            lemma_index(va, ls);
            self.lemma_entry(s, i);
            assert(table_index(v, ls) == table_index(va, ls));
            if let Entry::Table { addr } = F::interp(self.contents()[s][i], ls) {
                self.lemma_same_page_visits(addr, (ls - 1) as nat, va, v, t);
            }
        }
    }

    /// If the walk of `va` reaches table `t`, the walks that use `t`'s entry for `va` are those
    /// of the addresses in the same page as `va`, of the size that `t`'s entries map.
    pub(super) proof fn lemma_uses(&self, va: u64, t: u64, v: u64)
        requires
            self.wf(),
            visits::<F>(self.contents(), self.root, self.levels as nat, va, t),
        ensures
            self.uses(v, t, table_index(va, self.nodes@[t].level) as int) == same_page(
                v,
                va,
                self.nodes@[t].level,
                self.levels as nat,
            ),
    {
        let level = self.nodes@[t].level;
        self.lemma_visits_level(self.root, self.levels as nat, va, t);
        if self.uses(v, t, table_index(va, level) as int) {
            self.lemma_visits_same_page(v, va, t);
            assert forall|l: nat| level <= l <= self.levels implies #[trigger] table_index(v, l)
                == table_index(va, l) by {
                if l > level {
                    assert(table_index(v, l) == table_index(va, l));
                }
            }
        }
        if same_page(v, va, level, self.levels as nat) {
            assert(table_index(v, level) == table_index(va, level));
            self.lemma_same_page_visits(self.root, self.levels as nat, va, v, t);
        }
    }

    /// Setting entry `i` of table `t`, which references no table, to `entry`, which references
    /// none either, keeps the tree well formed, and it changes exactly the walks that use the
    /// entry.
    pub(super) proof fn lemma_write_leaf(&self, post: Self, t: u64, i: int, entry: u64)
        requires
            self.wf(),
            self.nodes@.contains_key(t),
            0 <= i < 512,
            !(F::interp(self.contents()[t][i], self.nodes@[t].level) is Table),
            self.leaf_ok(entry, self.nodes@[t].level),
            post.mem.inv(),
            post.nodes@ == self.nodes@,
            post.root == self.root,
            post.levels == self.levels,
            post.max_leaf == self.max_leaf,
            post.max_phys == self.max_phys,
            post.contents() == self.contents().insert(t, self.contents()[t].update(i, entry)),
        ensures
            post.wf(),
            forall|va: u64| #[trigger]
                post@(va) == if self.uses(va, t, i) {
                    leaf_of::<F>(entry, self.nodes@[t].level)
                } else {
                    self@(va)
                },
            forall|va: u64|
                self.uses(va, t, i) ==> #[trigger] self@(va) == leaf_of::<F>(
                    self.contents()[t][i],
                    self.nodes@[t].level,
                ),
    {
        let level = self.nodes@[t].level;
        assert(post.contents().dom() =~= post.nodes@.dom());
        assert forall|x: u64| #[trigger] post.nodes@.contains_key(x) implies post.node_ok(x) by {
            assert(self.node_ok(x));
            if x != self.root {
                let n = self.nodes@[x];
                assert(self.entry_ok(n.parent, n.index as int));
            }
        }
        assert forall|x: u64, j: int|
            post.nodes@.contains_key(x) && 0 <= j < 512 implies #[trigger] post.entry_ok(x, j) by {
            assert(self.entry_ok(x, j));
        }
        assert forall|va: u64| #[trigger]
            post@(va) == if self.uses(va, t, i) {
                leaf_of::<F>(entry, level)
            } else {
                self@(va)
            } by {
            if self.uses(va, t, i) {
                self.lemma_visits_frame(post.contents(), self.root, self.levels as nat, va, t);
                post.lemma_walk_visits(post.root, post.levels as nat, va, t);
            } else {
                self.lemma_walk_update(post.contents(), t, i, self.root, self.levels as nat, va);
            }
        }
        assert forall|va: u64| self.uses(va, t, i) implies #[trigger] self@(va) == leaf_of::<F>(
            self.contents()[t][i],
            level,
        ) by {
            self.lemma_walk_visits(self.root, self.levels as nat, va, t);
        }
    }

    /// Setting entry `i` of table `t`, which references no table, to `entry`, which references
    /// the new table `child`, whose entries reference no table, keeps the tree well formed, and
    /// it changes exactly the walks that use the entry: they go on in `child`.
    pub(super) proof fn lemma_write_link(&self, post: Self, t: u64, i: int, entry: u64, child: u64)
        requires
            self.wf(),
            self.nodes@.contains_key(t),
            0 <= i < 512,
            !(F::interp(self.contents()[t][i], self.nodes@[t].level) is Table),
            F::wf(entry, self.nodes@[t].level),
            F::interp(entry, self.nodes@[t].level) == (Entry::Table::<F::Attrs> { addr: child }),
            encodable::<F>(Entry::Table { addr: child }, self.nodes@[t].level),
            !self.nodes@.contains_key(child),
            child < self.max_phys,
            post.mem.inv(),
            post.nodes@ == self.nodes@.insert(
                child,
                Node { level: (self.nodes@[t].level - 1) as nat, parent: t, index: i as nat },
            ),
            post.root == self.root,
            post.levels == self.levels,
            post.max_leaf == self.max_leaf,
            post.max_phys == self.max_phys,
            post.contents().dom() == self.contents().dom().insert(child),
            forall|x: u64| #[trigger]
                self.nodes@.contains_key(x) && x != t ==> post.contents()[x] == self.contents()[x],
            post.contents()[t] == self.contents()[t].update(i, entry),
            post.contents()[child].len() == 512,
            forall|j: int|
                0 <= j < 512 ==> self.leaf_ok(
                    #[trigger] post.contents()[child][j],
                    (self.nodes@[t].level - 1) as nat,
                ),
        ensures
            post.wf(),
            forall|va: u64| #[trigger]
                post@(va) == if self.uses(va, t, i) {
                    leaf_of::<F>(
                        post.contents()[child][table_index(
                            va,
                            (self.nodes@[t].level - 1) as nat,
                        ) as int],
                        (self.nodes@[t].level - 1) as nat,
                    )
                } else {
                    self@(va)
                },
            forall|va: u64|
                self.uses(va, t, i) ==> #[trigger] self@(va) == leaf_of::<F>(
                    self.contents()[t][i],
                    self.nodes@[t].level,
                ),
    {
        let level = self.nodes@[t].level;
        assert(self.node_ok(t));
        assert(post.contents().dom() =~= post.nodes@.dom());
        assert forall|x: u64| #[trigger] post.nodes@.contains_key(x) implies post.node_ok(x) by {
            if x != child {
                assert(self.node_ok(x));
                if x != self.root {
                    let n = self.nodes@[x];
                    assert(self.entry_ok(n.parent, n.index as int));
                }
            }
        }
        assert forall|x: u64, j: int|
            post.nodes@.contains_key(x) && 0 <= j < 512 implies #[trigger] post.entry_ok(x, j) by {
            if x != child {
                assert(self.entry_ok(x, j));
            }
        }
        assert forall|va: u64| #[trigger]
            post@(va) == if self.uses(va, t, i) {
                leaf_of::<F>(
                    post.contents()[child][table_index(va, (level - 1) as nat) as int],
                    (level - 1) as nat,
                )
            } else {
                self@(va)
            } by {
            if self.uses(va, t, i) {
                lemma_index(va, (level - 1) as nat);
                self.lemma_visits_frame(post.contents(), self.root, self.levels as nat, va, t);
                post.lemma_walk_visits(post.root, post.levels as nat, va, t);
                assert(post.contents()[t][i] == entry);
                assert(walk::<F>(post.contents(), t, level, va) == walk::<F>(
                    post.contents(),
                    child,
                    (level - 1) as nat,
                    va,
                ));
                assert(post.entry_ok(child, table_index(va, (level - 1) as nat) as int));
            } else {
                self.lemma_walk_update(post.contents(), t, i, self.root, self.levels as nat, va);
            }
        }
        assert forall|va: u64| self.uses(va, t, i) implies #[trigger] self@(va) == leaf_of::<F>(
            self.contents()[t][i],
            level,
        ) by {
            self.lemma_walk_visits(self.root, self.levels as nat, va, t);
        }
    }
}

} // verus!
