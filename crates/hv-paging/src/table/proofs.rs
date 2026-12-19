// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about page tables.

use vstd::prelude::*;

use hv_hwspec::addr::PhysMem;
use hv_hwspec::table::table_index;

use super::spec::*;
use super::*;
use crate::format::{MAX_PHYS, encodable, page_size};

verus! {

/// Physical memory that holds the frames of `big` with their entries holds those of `small`,
/// which `big` holds.
pub proof fn lemma_agrees_submap(pm: PhysMem, big: Map<u64, Seq<u64>>, small: Map<u64, Seq<u64>>)
    requires
        agrees(pm, big),
        small.submap_of(big),
    ensures
        agrees(pm, small),
{
    assert forall|t: u64, i: u64|
        #![trigger small[t][i as int]]
        small.contains_key(t) && i < 512 implies pm(t | (i << 3)) == small[t][i as int] by {
        assert(big[t][i as int] == small[t][i as int]);
    }
}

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

/// Adding a frame that `s` doesn't hold to `s`, which holds no frame twice, adds it to its set,
/// and still holds each frame once.
pub(super) proof fn lemma_push_set(s: Seq<u64>, f: u64)
    requires
        s.no_duplicates(),
        !s.to_set().contains(f),
    ensures
        s.push(f).no_duplicates(),
        s.push(f).to_set() == s.to_set().insert(f),
{
    s.to_set_ensures();
    let t = s.push(f);
    assert forall|i: int, j: int| 0 <= i < t.len() && 0 <= j < t.len() && i != j implies t[i]
        != t[j] by {
        if i < s.len() && j < s.len() {
            assert(s[i] != s[j]);
        } else if i < s.len() {
            assert(s.to_set().contains(s[i]));
        } else {
            assert(s.to_set().contains(s[j]));
        }
    }
    t.to_set_ensures();
    assert forall|x: u64| #[trigger] t.to_set().contains(x) == s.to_set().insert(f).contains(x) by {
        if s.contains(x) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert(t[i] == x);
        }
        if t.contains(x) && x != f {
            let i = choose|i: int| 0 <= i < t.len() && t[i] == x;
            assert(s[i] == x);
        }
        assert(t[s.len() as int] == f);
    }
    assert(t.to_set() =~= s.to_set().insert(f));
}

/// Dropping the last frame of `s`, which holds no frame twice, takes it out of its set.
pub(super) proof fn lemma_drop_last_set(s: Seq<u64>)
    requires
        s.len() > 0,
        s.no_duplicates(),
    ensures
        s.drop_last().no_duplicates(),
        s.to_set().contains(s.last()),
        s.drop_last().to_set() == s.to_set().remove(s.last()),
{
    let d = s.drop_last();
    assert(s =~= d.push(s.last()));
    assert forall|i: int, j: int| 0 <= i < d.len() && 0 <= j < d.len() && i != j implies d[i]
        != d[j] by {
        assert(s[i] != s[j]);
    }
    d.to_set_ensures();
    assert(!d.to_set().contains(s.last())) by {
        if d.contains(s.last()) {
            let j = choose|j: int| 0 <= j < d.len() && d[j] == s.last();
            assert(s[j] == s[s.len() - 1]);
        }
    }
    lemma_push_set(d, s.last());
    assert(d.to_set() =~= s.to_set().remove(s.last()));
}

/// No frame in the set of `s`, none of whose frames `u` holds, is in `u`.
pub(super) proof fn lemma_fresh_set(s: Seq<u64>, u: Set<u64>)
    requires
        forall|j: int| 0 <= j < s.len() ==> !u.contains(#[trigger] s[j]),
    ensures
        forall|x: u64| #[trigger] s.to_set().contains(x) ==> !u.contains(x),
{
    s.to_set_ensures();
    assert forall|x: u64| #[trigger] s.to_set().contains(x) implies !u.contains(x) by {
        let j = choose|j: int| 0 <= j < s.len() && s[j] == x;
    }
}

/// Adding the set of `s`, none of whose frames `u` holds, to `u`, and taking it out again, gives
/// `u` back.
pub(super) proof fn lemma_disjoint_set(s: Seq<u64>, u: Set<u64>)
    requires
        forall|j: int| 0 <= j < s.len() ==> !u.contains(#[trigger] s[j]),
    ensures
        u.union(s.to_set()).difference(s.to_set()) == u,
{
    lemma_fresh_set(s, u);
    assert(u.union(s.to_set()).difference(s.to_set()) =~= u);
}

/// `with_index(va, level, i)` selects entry `i` at `level`, and the same entries as `va` at the
/// other levels.
proof fn lemma_with_index(va: u64, level: nat, i: u64, l: nat)
    requires
        1 <= level <= 5,
        1 <= l <= 5,
        i < 512,
    ensures
        table_index(with_index(va, level, i), l) == if l == level {
            i
        } else {
            table_index(va, l)
        },
{
    let s = hv_hwspec::table::level_shift(level);
    let t = hv_hwspec::table::level_shift(l);
    if l == level {
        assert((((va & !(0x1ffu64 << s)) | (i << s)) >> s) & 0x1ff == i) by (bit_vector)
            requires
                i < 512,
                s <= 48,
        ;
    } else {
        assert((((va & !(0x1ffu64 << s)) | (i << s)) >> t) & 0x1ff == (va >> t) & 0x1ff)
            by (bit_vector)
            requires
                s <= 48,
                t <= 48,
                i < 512,
                t + 9 <= s || s + 9 <= t,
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

/// A walk that keeps in `new` the tables that it reads in `old` drops none of them.
pub proof fn lemma_keeps_or_drops<F: Format>(
    old: Map<u64, Seq<u64>>,
    new: Map<u64, Seq<u64>>,
    root: u64,
    levels: nat,
    table: u64,
    level: nat,
    va: u64,
)
    requires
        keeps_tables::<F>(old, new, table, level, va),
    ensures
        keeps_or_drops::<F>(old, new, root, levels, table, level, va),
    decreases level,
{
    if level > 0 {
        if let Entry::Table { addr } = F::interp(old[table][table_index(va, level) as int], level) {
            lemma_keeps_or_drops::<F>(old, new, root, levels, addr, (level - 1) as nat, va);
        }
    }
}

/// A walk that keeps in `new` the tables that it reads in `old` reaches in `new` every table that
/// it reaches in `old`.
pub proof fn lemma_keeps_visits<F: Format>(
    old: Map<u64, Seq<u64>>,
    new: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    va: u64,
    t: u64,
)
    requires
        keeps_tables::<F>(old, new, table, level, va),
        visits::<F>(old, table, level, va, t),
    ensures
        visits::<F>(new, table, level, va, t),
    decreases level,
{
    if table != t {
        if let Entry::Table { addr } = F::interp(old[table][table_index(va, level) as int], level) {
            lemma_keeps_visits::<F>(old, new, addr, (level - 1) as nat, va, t);
        }
    }
}

/// A history that extends a disciplined one with changes that each keep what [`step_ok`] says is
/// disciplined from the same memory.
pub proof fn lemma_disciplined_extend<F: Format>(
    h: Seq<Map<u64, Seq<u64>>>,
    s: int,
    g: Seq<Map<u64, Seq<u64>>>,
    root: u64,
    levels: nat,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        disciplined::<F>(h, s, root, levels, max_leaf, max_phys),
        h.len() <= g.len(),
        forall|j: int| 0 <= j < h.len() ==> #[trigger] g[j] == h[j],
        forall|k: int|
            h.len() - 1 <= k < g.len() - 1 ==> #[trigger] step_ok::<F>(
                g,
                k,
                root,
                levels,
                max_leaf,
                max_phys,
            ),
    ensures
        disciplined::<F>(g, s, root, levels, max_leaf, max_phys),
{
    reveal(disciplined);
    assert(g[s] == h[s]);
    assert forall|k: int| s <= k < g.len() - 1 implies #[trigger] step_ok::<F>(
        g,
        k,
        root,
        levels,
        max_leaf,
        max_phys,
    ) by {
        if k < h.len() - 1 {
            assert(step_ok::<F>(h, k, root, levels, max_leaf, max_phys));
            reveal(step_ok);
            assert(g[k] == h[k]);
            assert(g[k + 1] == h[k + 1]);
            assert forall|va: u64, t: u64| #[trigger]
                visits::<F>(g[k], root, levels, va, t) && unvisited::<F>(
                    g[k + 1],
                    root,
                    levels,
                    t,
                ) implies k + 2 < g.len() && g[k + 2] == g[k + 1].remove(t) by {
                assert(visits::<F>(h[k], root, levels, va, t));
                assert(g[k + 2] == h[k + 2]);
            }
        }
    }
}

/// A history that's disciplined from `s` up to its memory `h.len() - 1`, and from there on, is
/// disciplined from `s`: changes that each keep it compose.
pub proof fn lemma_disciplined_concat<F: Format>(
    h: Seq<Map<u64, Seq<u64>>>,
    s: int,
    g: Seq<Map<u64, Seq<u64>>>,
    root: u64,
    levels: nat,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        disciplined::<F>(h, s, root, levels, max_leaf, max_phys),
        disciplined::<F>(g, h.len() - 1, root, levels, max_leaf, max_phys),
        h.len() <= g.len(),
        forall|j: int| 0 <= j < h.len() ==> #[trigger] g[j] == h[j],
    ensures
        disciplined::<F>(g, s, root, levels, max_leaf, max_phys),
{
    reveal(disciplined);
    lemma_disciplined_extend::<F>(h, s, g, root, levels, max_leaf, max_phys);
}

/// A table that a walk of `va` from `table` reaches in `old`, through a change to `new` that keeps
/// or drops the tables that the walk reads, the walk reaches the same way in `new`, unless the
/// change dropped it: then it's empty in `old`, at its level, and stays as it was in `new`.
pub proof fn lemma_kept_or_dropped<F: Format>(
    old: Map<u64, Seq<u64>>,
    new: Map<u64, Seq<u64>>,
    root: u64,
    levels: nat,
    table: u64,
    level: nat,
    va: u64,
    t: u64,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<F>(old, table, level, va, max_leaf, max_phys),
        keeps_or_drops::<F>(old, new, root, levels, table, level, va),
        visits::<F>(old, table, level, va, t),
    ensures
        visits::<F>(new, table, level, va, t) || {
            &&& exists|l: nat| #[trigger] empty_table::<F>(old, t, l)
            &&& new.contains_key(t)
            &&& new[t] == old[t]
            &&& t % 0x1000 == 0
            &&& t < max_phys
        },
    decreases level,
{
    if table != t {
        let i = table_index(va, level) as int;
        if let Entry::Table { addr } = F::interp(old[table][i], level) {
            if new.contains_key(table) && new[table][i] == old[table][i] && keeps_or_drops::<F>(
                old,
                new,
                root,
                levels,
                addr,
                (level - 1) as nat,
                va,
            ) {
                lemma_kept_or_dropped::<F>(
                    old,
                    new,
                    root,
                    levels,
                    addr,
                    (level - 1) as nat,
                    va,
                    t,
                    max_leaf,
                    max_phys,
                );
            } else if addr == t {
                assert(empty_table::<F>(old, t, (level - 1) as nat));
            } else {
                // A dropped table is empty, so no walk goes on below it.
                lemma_index(va, (level - 1) as nat);
                assert(F::interp(
                    old[addr][table_index(va, (level - 1) as nat) as int],
                    (level - 1) as nat,
                ) is Absent);
            }
        }
    }
}

/// In a history whose memories from `s` on only lose frames, a later memory holds only frames
/// that an earlier one does.
pub proof fn lemma_shrinking(h: Seq<Map<u64, Seq<u64>>>, s: int, j: int, k: int)
    requires
        shrinking(h, s),
        s <= j <= k < h.len(),
    ensures
        h[k].dom() <= h[j].dom(),
    decreases k - j,
{
    if j < k {
        lemma_shrinking(h, s, j, k - 1);
        assert(h[k].dom() <= h[k - 1].dom());
    }
}

/// A history whose memories only lose frames from `s` up to its memory `h.len() - 1`, and from
/// there on, only loses them from `s`: changes that each take no frame compose.
pub proof fn lemma_shrinking_concat(h: Seq<Map<u64, Seq<u64>>>, s: int, g: Seq<Map<u64, Seq<u64>>>)
    requires
        shrinking(h, s),
        shrinking(g, h.len() - 1),
        h.len() <= g.len(),
        forall|j: int| 0 <= j < h.len() ==> #[trigger] g[j] == h[j],
    ensures
        shrinking(g, s),
{
    assert forall|k: int| s <= k < g.len() - 1 implies g[k + 1].dom() <= #[trigger] g[k].dom() by {
        if k < h.len() - 1 {
            assert(g[k] == h[k]);
            assert(g[k + 1] == h[k + 1]);
            assert(h[k + 1].dom() <= h[k].dom());
        }
    }
}

/// A history whose memories only gain frames from `s` up to its memory `h.len() - 1`, and from
/// there on, only gains them from `s`: changes that each give no table up compose.
pub proof fn lemma_growing_concat(h: Seq<Map<u64, Seq<u64>>>, s: int, g: Seq<Map<u64, Seq<u64>>>)
    requires
        growing(h, s),
        growing(g, h.len() - 1),
        h.len() <= g.len(),
        forall|j: int| 0 <= j < h.len() ==> #[trigger] g[j] == h[j],
    ensures
        growing(g, s),
{
    assert forall|k: int| s <= k < g.len() - 1 implies #[trigger] g[k].dom() <= g[k + 1].dom() by {
        if k < h.len() - 1 {
            assert(g[k] == h[k]);
            assert(g[k + 1] == h[k + 1]);
            assert(h[k].dom() <= h[k + 1].dom());
        }
    }
}

/// A table that a walk reaches, reading only well-formed entries, is in the memory.
pub proof fn lemma_visits_dom<F: Format>(
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    va: u64,
    t: u64,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<F>(mem, table, level, va, max_leaf, max_phys),
        visits::<F>(mem, table, level, va, t),
    ensures
        mem.contains_key(t),
    decreases level,
{
    if table != t {
        if let Entry::Table { addr } = F::interp(mem[table][table_index(va, level) as int], level) {
            lemma_visits_dom::<F>(mem, addr, (level - 1) as nat, va, t, max_leaf, max_phys);
        }
    }
}

/// The changes of a disciplined history whose memories only gain frames drop no table: a change
/// that drops one gives it up next (`step_ok`).
pub proof fn lemma_no_drop<F: Format>(
    h: Seq<Map<u64, Seq<u64>>>,
    s: int,
    root: u64,
    levels: nat,
    max_leaf: nat,
    max_phys: u64,
    k: int,
    va: u64,
    t: u64,
)
    requires
        disciplined::<F>(h, s, root, levels, max_leaf, max_phys),
        growing(h, s),
        s <= k < h.len() - 1,
        visits::<F>(h[k], root, levels, va, t),
    ensures
        !unvisited::<F>(h[k + 1], root, levels, t),
{
    reveal(disciplined);
    reveal(step_ok);
    if k > s {
        assert(step_ok::<F>(h, k - 1, root, levels, max_leaf, max_phys));
        assert(h[(k - 1) + 1] == h[k]);
    }
    assert(walk_wf::<F>(h[k], root, levels, va, max_leaf, max_phys));
    lemma_visits_dom::<F>(h[k], root, levels, va, t, max_leaf, max_phys);
    if unvisited::<F>(h[k + 1], root, levels, t) {
        assert(step_ok::<F>(h, k, root, levels, max_leaf, max_phys));
        assert(h[k + 2] == h[k + 1].remove(t));
        assert(h[k].dom() <= h[k + 1].dom());
        assert(h[k + 1].dom() <= h[k + 2].dom());
    }
}

impl<F: Format, M: TableMem> PageTable<F, M> {
    /// The frames that hold the tables are the ones that the memory holds.
    pub proof fn lemma_frames(&self)
        ensures
            self.frames() == self.contents().dom(),
    {
    }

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

    /// The walk of `va` from table `t`, at `level`, finds the same in any memory that holds the
    /// tree's frames with their entries, since it reads only those.
    proof fn lemma_walk_supermap_from(&self, m: Map<u64, Seq<u64>>, t: u64, level: nat, va: u64)
        requires
            self.wf(),
            self.has_node(t, level),
            self.contents().submap_of(m),
        ensures
            walk::<F>(m, t, level, va) == walk::<F>(self.contents(), t, level, va),
        decreases level,
    {
        if level > 0 {
            let i = table_index(va, level) as int;
            lemma_index(va, level);
            self.lemma_entry(t, i);
            assert(self.contents().dom().contains(t) && m.dom().contains(t));
            assert(m[t] == self.contents()[t]);
            if let Entry::Table { addr } = F::interp(self.contents()[t][i], level) {
                self.lemma_walk_supermap_from(m, addr, (level - 1) as nat, va);
            }
        }
    }

    /// Every memory that holds the tree's frames with their entries translates each address as
    /// the tree does, whatever else it holds: frames that the tree doesn't link, such as a table
    /// that a change fills before it links it, or one that it unlinked.
    pub proof fn lemma_walk_supermap(&self, m: Map<u64, Seq<u64>>)
        requires
            self.wf(),
            self.contents().submap_of(m),
        ensures
            forall|va: u64| #[trigger]
                walk::<F>(m, self.spec_root(), self.spec_levels() as nat, va) == self@(va),
    {
        assert forall|va: u64| #[trigger]
            walk::<F>(m, self.spec_root(), self.spec_levels() as nat, va) == self@(va) by {
            self.lemma_walk_supermap_from(m, self.root, self.levels as nat, va);
        }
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

    /// The table, at the level of the page that a walk from table `s` finds, whose entry for `va`
    /// maps that page.
    proof fn lemma_leaf_table(&self, s: u64, ls: nat, va: u64) -> (t: u64)
        requires
            self.wf(),
            self.has_node(s, ls),
            walk::<F>(self.contents(), s, ls, va) is Some,
        ensures
            visits::<F>(self.contents(), s, ls, va, t),
            self.has_node(t, walk::<F>(self.contents(), s, ls, va)->0.level as nat),
            leaf_of::<F>(
                self.contents()[t][table_index(va, self.nodes@[t].level) as int],
                self.nodes@[t].level,
            ) == walk::<F>(self.contents(), s, ls, va),
        decreases ls,
    {
        let i = table_index(va, ls) as int;
        lemma_index(va, ls);
        self.lemma_entry(s, i);
        if let Entry::Table { addr } = F::interp(self.contents()[s][i], ls) {
            self.lemma_leaf_table(addr, (ls - 1) as nat, va)
        } else {
            s
        }
    }

    /// The addresses in the page that maps `va` map to that page.
    pub proof fn lemma_same_leaf(&self, va: u64, v: u64)
        requires
            self.wf(),
            self@(va) matches Some(leaf) && same_page(
                v,
                va,
                leaf.level as nat,
                self.spec_levels() as nat,
            ),
        ensures
            self@(v) == self@(va),
    {
        let t = self.lemma_leaf_table(self.root, self.levels as nat, va);
        let level = self.nodes@[t].level;
        self.lemma_same_page_visits(self.root, self.levels as nat, va, v, t);
        self.lemma_walk_visits(self.root, self.levels as nat, va, t);
        self.lemma_walk_visits(self.root, self.levels as nat, v, t);
        assert(table_index(v, level) == table_index(va, level));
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

    /// The slot of `va` at `level` is also the slot of every address in the same page at
    /// `level`: their walks reach the same table and use the same absent entry. So `remap` can
    /// fill the slot that `unmap` left through any address in the page.
    pub proof fn lemma_same_page_slot(&self, va: u64, v: u64, level: nat)
        requires
            self.wf(),
            self.slot(va, level),
            same_page(v, va, level, self.spec_levels() as nat),
        ensures
            self.slot(v, level),
    {
        let t = choose|t: u64| self.slot_at(va, level, t);
        self.lemma_uses(va, t, v);
        assert(table_index(v, level) == table_index(va, level));
        assert(self.slot_at(v, level, t));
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

    /// The walk of `va` from the root reaches at most one table at each level.
    pub(super) proof fn lemma_visits_unique(&self, va: u64, a: u64, b: u64)
        requires
            self.wf(),
            visits::<F>(self.contents(), self.root, self.levels as nat, va, a),
            visits::<F>(self.contents(), self.root, self.levels as nat, va, b),
            self.nodes@[a].level == self.nodes@[b].level,
        ensures
            a == b,
        decreases self.levels - self.nodes@[a].level,
    {
        self.lemma_visits_level(self.root, self.levels as nat, va, a);
        self.lemma_visits_level(self.root, self.levels as nat, va, b);
        if a != self.root && b != self.root {
            assert(self.node_ok(a));
            assert(self.node_ok(b));
            self.lemma_visits_parent(self.root, self.levels as nat, va, a);
            self.lemma_visits_parent(self.root, self.levels as nat, va, b);
            self.lemma_visits_unique(va, self.nodes@[a].parent, self.nodes@[b].parent);
        }
    }

    /// If the walk of `va` from the root reaches table `s` below table `t`, it goes on from `t`:
    /// `t`'s entry for `va` references a table.
    pub(super) proof fn lemma_visits_below(&self, va: u64, t: u64, s: u64)
        requires
            self.wf(),
            visits::<F>(self.contents(), self.root, self.levels as nat, va, t),
            visits::<F>(self.contents(), self.root, self.levels as nat, va, s),
            self.nodes@[s].level < self.nodes@[t].level,
        ensures
            F::interp(
                self.contents()[t][table_index(va, self.nodes@[t].level) as int],
                self.nodes@[t].level,
            ) is Table,
        decreases self.nodes@[t].level - self.nodes@[s].level,
    {
        self.lemma_visits_level(self.root, self.levels as nat, va, t);
        self.lemma_visits_level(self.root, self.levels as nat, va, s);
        assert(self.node_ok(s));
        let p = self.nodes@[s].parent;
        self.lemma_visits_parent(self.root, self.levels as nat, va, s);
        if self.nodes@[p].level == self.nodes@[t].level {
            self.lemma_visits_unique(va, p, t);
        } else {
            self.lemma_visits_below(va, t, p);
        }
    }

    /// A walk from table `s` reaches the same tables in `mem`, if `mem` holds the same entries in
    /// every table of the tree but maybe entry `i` of table `t`, and the walk doesn't use that
    /// entry.
    pub(super) proof fn lemma_visits_update(
        &self,
        mem: Map<u64, Seq<u64>>,
        t: u64,
        i: int,
        s: u64,
        ls: nat,
        va: u64,
        target: u64,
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
            visits::<F>(mem, s, ls, va, target) == visits::<F>(self.contents(), s, ls, va, target),
        decreases ls,
    {
        if ls > 0 && s != target {
            let j = table_index(va, ls) as int;
            lemma_index(va, ls);
            self.lemma_entry(s, j);
            assert(mem[s][j] == self.contents()[s][j]);
            if let Entry::Table { addr } = F::interp(self.contents()[s][j], ls) {
                self.lemma_visits_update(mem, t, i, addr, (ls - 1) as nat, va, target);
            }
        }
    }

    /// Setting entry `i` of table `t`, which references no table, to `entry` keeps every slot but
    /// those of the walks that use the entry, at its level; it keeps them all if the entry wasn't
    /// absent; and if `entry` is absent, it's a slot of the walks that use it. Other changes may
    /// add tables.
    pub(super) proof fn lemma_write_slots(&self, post: Self, t: u64, i: int, entry: u64)
        requires
            self.wf(),
            self.nodes@.contains_key(t),
            0 <= i < 512,
            !(F::interp(self.contents()[t][i], self.nodes@[t].level) is Table),
            post.root == self.root,
            post.levels == self.levels,
            forall|x: u64| #[trigger]
                self.nodes@.contains_key(x) ==> post.nodes@.contains_key(x) && post.nodes@[x]
                    == self.nodes@[x],
            forall|x: u64| #[trigger]
                self.nodes@.contains_key(x) && x != t ==> post.contents()[x] == self.contents()[x],
            post.contents()[t] == self.contents()[t].update(i, entry),
        ensures
            forall|v: u64, l: nat| #[trigger]
                self.slot(v, l) && !(self.uses(v, t, i) && l == self.nodes@[t].level) ==> post.slot(
                    v,
                    l,
                ),
            !(F::interp(self.contents()[t][i], self.nodes@[t].level) is Absent) ==> forall|
                v: u64,
                l: nat,
            | #[trigger]
                self.slot(v, l) ==> post.slot(v, l),
            F::interp(entry, self.nodes@[t].level) is Absent ==> forall|v: u64|
                self.uses(v, t, i) ==> #[trigger] post.slot(v, self.nodes@[t].level),
    {
        let level = self.nodes@[t].level;
        assert forall|v: u64, l: nat| #[trigger]
            self.slot(v, l) && (!(self.uses(v, t, i) && l == level) || !(F::interp(
                self.contents()[t][i],
                level,
            ) is Absent)) implies post.slot(v, l) by {
            let s = choose|s: u64| self.slot_at(v, l, s);
            let idx = table_index(v, l) as int;
            self.lemma_visits_level(self.root, self.levels as nat, v, s);
            if self.uses(v, t, i) {
                if l < level {
                    self.lemma_visits_below(v, t, s);
                } else if l > level {
                    self.lemma_visits_below(v, s, t);
                } else {
                    self.lemma_visits_unique(v, s, t);
                }
            } else {
                lemma_index(v, l);
                self.lemma_visits_update(
                    post.contents(),
                    t,
                    i,
                    self.root,
                    self.levels as nat,
                    v,
                    s,
                );
                assert(post.contents()[s][idx] == self.contents()[s][idx]);
                assert(post.slot_at(v, l, s));
            }
        }
        assert forall|v: u64|
            F::interp(entry, level) is Absent && self.uses(v, t, i) implies #[trigger] post.slot(
            v,
            level,
        ) by {
            self.lemma_visits_frame(post.contents(), self.root, self.levels as nat, v, t);
            assert(post.slot_at(v, level, t));
        }
    }

    /// The walk of `va` from table `s` keeps the tables that it reads in `new`, if `new` keeps
    /// every entry of the tree that references a table.
    proof fn lemma_keeps_from(&self, new: Map<u64, Seq<u64>>, s: u64, ls: nat, va: u64)
        requires
            self.wf(),
            self.has_node(s, ls),
            self.keeps_links(new),
        ensures
            keeps_tables::<F>(self.contents(), new, s, ls, va),
        decreases ls,
    {
        if ls > 0 {
            let i = table_index(va, ls) as int;
            lemma_index(va, ls);
            self.lemma_entry(s, i);
            if let Entry::Table { addr } = F::interp(self.contents()[s][i], ls) {
                self.lemma_keeps_from(new, addr, (ls - 1) as nat, va);
            }
        }
    }

    /// Every walk from the root keeps the tables that it reads in `new`, if `new` keeps every
    /// entry of the tree that references a table.
    pub(super) proof fn lemma_keeps(&self, new: Map<u64, Seq<u64>>)
        requires
            self.wf(),
            self.keeps_links(new),
        ensures
            forall|va: u64| #[trigger]
                keeps_tables::<F>(self.contents(), new, self.root, self.levels as nat, va),
    {
        assert forall|va: u64| #[trigger]
            keeps_tables::<F>(self.contents(), new, self.root, self.levels as nat, va) by {
            self.lemma_keeps_from(new, self.root, self.levels as nat, va);
        }
    }

    /// If every empty table but the root is on the walk of `va`, the only one that may be empty
    /// is the last that the walk reaches, `t`: the others reference the next one.
    pub(super) proof fn lemma_pruned_last(&self, va: u64, t: u64)
        requires
            self.wf(),
            self.pruned_but(va),
            visits::<F>(self.contents(), self.root, self.levels as nat, va, t),
            !(F::interp(
                self.contents()[t][table_index(va, self.nodes@[t].level) as int],
                self.nodes@[t].level,
            ) is Table),
        ensures
            forall|x: u64| #[trigger]
                self.nodes@.contains_key(x) && x != self.root && x != t ==> !self.empty(x),
    {
        assert forall|x: u64| #[trigger]
            self.nodes@.contains_key(x) && x != self.root && x != t implies !self.empty(x) by {
            if self.empty(x) {
                let lx = self.nodes@[x].level;
                let lt = self.nodes@[t].level;
                self.lemma_visits_level(self.root, self.levels as nat, va, x);
                self.lemma_visits_level(self.root, self.levels as nat, va, t);
                lemma_index(va, lx);
                if lx < lt {
                    self.lemma_visits_below(va, t, x);
                } else if lx == lt {
                    self.lemma_visits_unique(va, x, t);
                } else {
                    self.lemma_visits_below(va, x, t);
                    assert(F::interp(self.contents()[x][table_index(va, lx) as int], lx) is Table);
                }
            }
        }
    }

    /// Rewriting entry `i` of table `t`, which maps a page, keeps every empty table but the root on
    /// the walk of `w`, if that walk reaches `t`: it can't use the entry, which would end it in
    /// `t`, above the empty tables that it reaches.
    pub(super) proof fn lemma_write_pruned_but(&self, post: Self, t: u64, i: int, w: u64)
        requires
            self.wf(),
            self.pruned_but(w),
            self.nodes@.contains_key(t),
            visits::<F>(self.contents(), self.root, self.levels as nat, w, t),
            0 <= i < 512,
            F::interp(self.contents()[t][i], self.nodes@[t].level) is Page,
            post.nodes@ == self.nodes@,
            post.root == self.root,
            post.levels == self.levels,
            forall|x: u64| #[trigger]
                self.nodes@.contains_key(x) && x != t ==> post.contents()[x] == self.contents()[x],
            forall|j: int|
                0 <= j < 512 && j != i ==> #[trigger] post.contents()[t][j]
                    == self.contents()[t][j],
        ensures
            post.pruned_but(w),
    {
        let lt = self.nodes@[t].level;
        assert forall|x: u64| #[trigger]
            post.nodes@.contains_key(x) && x != post.root && post.empty(x) implies visits::<F>(
            post.contents(),
            post.root,
            post.levels as nat,
            w,
            x,
        ) by {
            if x == t {
                self.lemma_visits_frame(post.contents(), self.root, self.levels as nat, w, t);
            } else {
                assert(post.contents()[x] == self.contents()[x]);
                assert(self.empty(x));
                if self.uses(w, t, i) {
                    let lx = self.nodes@[x].level;
                    lemma_index(w, lx);
                    if lx < lt {
                        self.lemma_visits_below(w, t, x);
                    } else if lx == lt {
                        self.lemma_visits_unique(w, x, t);
                    } else {
                        self.lemma_visits_below(w, x, t);
                    }
                }
                self.lemma_visits_update(
                    post.contents(),
                    t,
                    i,
                    self.root,
                    self.levels as nat,
                    w,
                    x,
                );
            }
        }
    }

    /// A walk from table `s`, other than the empty table `t`, finds the same and reaches the same
    /// tables but `t` in `mem`, if `mem` holds the same entries in every other table of the tree
    /// but `t` and its parent, and in the parent but in the entry that referenced `t`, which is
    /// absent in `mem`.
    proof fn lemma_unlink_walk(
        &self,
        mem: Map<u64, Seq<u64>>,
        t: u64,
        s: u64,
        ls: nat,
        va: u64,
        target: u64,
    )
        requires
            self.wf(),
            self.has_node(s, ls),
            s != t,
            target != t,
            self.nodes@.contains_key(t),
            t != self.root,
            self.empty(t),
            forall|x: u64| #[trigger]
                self.nodes@.contains_key(x) && x != t && x != self.nodes@[t].parent ==> mem[x]
                    == self.contents()[x],
            forall|j: int|
                0 <= j < 512 && j != self.nodes@[t].index
                    ==> #[trigger] mem[self.nodes@[t].parent][j]
                    == self.contents()[self.nodes@[t].parent][j],
            F::interp(
                mem[self.nodes@[t].parent][self.nodes@[t].index as int],
                self.nodes@[t].level + 1,
            ) is Absent,
        ensures
            walk::<F>(mem, s, ls, va) == walk::<F>(self.contents(), s, ls, va),
            visits::<F>(mem, s, ls, va, target) == visits::<F>(self.contents(), s, ls, va, target),
        decreases ls,
    {
        let p = self.nodes@[t].parent;
        let lt = self.nodes@[t].level;
        let j = table_index(va, ls) as int;
        lemma_index(va, ls);
        self.lemma_entry(s, j);
        assert(self.node_ok(t));
        if s == p && j == self.nodes@[t].index {
            lemma_index(va, lt);
            assert(F::interp(self.contents()[t][table_index(va, lt) as int], lt) is Absent);
            assert(walk::<F>(self.contents(), t, lt, va) is None);
            assert(!visits::<F>(self.contents(), t, lt, va, target));
        } else {
            assert(mem[s][j] == self.contents()[s][j]);
            if let Entry::Table { addr } = F::interp(self.contents()[s][j], ls) {
                self.lemma_unlink_walk(mem, t, addr, (ls - 1) as nat, va, target);
            }
        }
    }

    /// Setting the entry that references table `t`, which is empty, to `entry`, which is absent,
    /// and dropping `t` keeps the tree well formed and changes no translation, and the walks
    /// reach the same tables but `t`.
    pub(super) proof fn lemma_unlink(&self, post: Self, t: u64, entry: u64)
        requires
            self.wf(),
            self.nodes@.contains_key(t),
            t != self.root,
            self.empty(t),
            absent::<F>(entry, self.nodes@[t].level + 1),
            post.mem.inv(),
            post.nodes@ == self.nodes@.remove(t),
            post.root == self.root,
            post.levels == self.levels,
            post.max_leaf == self.max_leaf,
            post.max_phys == self.max_phys,
            post.contents() == self.contents().insert(
                self.nodes@[t].parent,
                self.contents()[self.nodes@[t].parent].update(self.nodes@[t].index as int, entry),
            ).remove(t),
        ensures
            post.wf(),
            forall|va: u64| #[trigger] post@(va) == self@(va),
            forall|va: u64, x: u64|
                x != t ==> #[trigger] visits::<F>(
                    post.contents(),
                    post.root,
                    post.levels as nat,
                    va,
                    x,
                ) == visits::<F>(self.contents(), self.root, self.levels as nat, va, x),
    {
        let p = self.nodes@[t].parent;
        let i = self.nodes@[t].index as int;
        let lt = self.nodes@[t].level;
        assert(self.node_ok(t));
        assert(self.node_ok(p));
        assert forall|x: u64| #[trigger]
            self.nodes@.contains_key(x) && x != self.root implies self.nodes@[x].parent != t by {
            assert(self.node_ok(x));
            if self.nodes@[x].parent == t {
                assert(F::interp(self.contents()[t][self.nodes@[x].index as int], lt) is Absent);
            }
        }
        assert(post.contents().dom() =~= post.nodes@.dom());
        assert forall|x: u64| #[trigger] post.nodes@.contains_key(x) implies post.node_ok(x) by {
            assert(self.node_ok(x));
            if x != self.root {
                let n = self.nodes@[x];
                assert(self.nodes@[n.parent].level == n.level + 1);
                if n.parent == p && n.index == i {
                    assert(F::interp(self.contents()[p][i], lt + 1) == (Entry::Table::<F::Attrs> {
                        addr: t,
                    }));
                }
            }
        }
        assert forall|x: u64, j: int|
            post.nodes@.contains_key(x) && 0 <= j < 512 implies #[trigger] post.entry_ok(x, j) by {
            assert(self.entry_ok(x, j));
        }
        assert forall|va: u64| #[trigger] post@(va) == self@(va) by {
            self.lemma_unlink_walk(
                post.contents(),
                t,
                self.root,
                self.levels as nat,
                va,
                self.root,
            );
        }
        assert forall|va: u64, x: u64| x != t implies #[trigger] visits::<F>(
            post.contents(),
            post.root,
            post.levels as nat,
            va,
            x,
        ) == visits::<F>(self.contents(), self.root, self.levels as nat, va, x) by {
            self.lemma_unlink_walk(post.contents(), t, self.root, self.levels as nat, va, x);
        }
    }

    /// The walk of some address from the root reaches table `x`: the one that selects, at each
    /// level above `x`, the entry that references the next table towards `x`.
    proof fn lemma_reach(&self, x: u64) -> (va: u64)
        requires
            self.wf(),
            self.nodes@.contains_key(x),
        ensures
            visits::<F>(self.contents(), self.root, self.levels as nat, va, x),
        decreases self.levels - self.nodes@[x].level,
    {
        assert(self.node_ok(x));
        if x == self.root {
            0
        } else {
            let n = self.nodes@[x];
            assert(self.node_ok(n.parent));
            let vp = self.lemma_reach(n.parent);
            let va = with_index(vp, n.level + 1, n.index as u64);
            assert forall|l: nat| n.level + 2 <= l <= self.levels implies #[trigger] table_index(
                va,
                l,
            ) == table_index(vp, l) by {
                lemma_with_index(vp, n.level + 1, n.index as u64, l);
            }
            self.lemma_same_page_visits(self.root, self.levels as nat, vp, va, n.parent);
            lemma_with_index(vp, n.level + 1, n.index as u64, n.level + 1);
            self.lemma_visits_next(self.root, self.levels as nat, va, n.parent, x);
            va
        }
    }

    /// In a pruned tree, some address maps a page through table `x`, which isn't empty: its
    /// entries lead to a page.
    pub(super) proof fn lemma_some_page(&self, x: u64) -> (va: u64)
        requires
            self.wf(),
            self.pruned(),
            self.nodes@.contains_key(x),
            !self.empty(x),
        ensures
            self@(va) is Some,
            visits::<F>(self.contents(), self.root, self.levels as nat, va, x),
        decreases self.nodes@[x].level,
    {
        let level = self.nodes@[x].level;
        let j = choose|j: int|
            0 <= j < 512 && !(F::interp(#[trigger] self.contents()[x][j], level) is Absent);
        self.lemma_entry(x, j);
        assert(self.node_ok(x));
        if let Entry::Table { addr } = F::interp(self.contents()[x][j], level) {
            assert(self.node_ok(addr));
            let va = self.lemma_some_page(addr);
            self.lemma_visits_parent(self.root, self.levels as nat, va, addr);
            va
        } else {
            let v = self.lemma_reach(x);
            let va = with_index(v, level, j as u64);
            assert forall|l: nat| level + 1 <= l <= self.levels implies #[trigger] table_index(
                va,
                l,
            ) == table_index(v, l) by {
                lemma_with_index(v, level, j as u64, l);
            }
            self.lemma_same_page_visits(self.root, self.levels as nat, v, va, x);
            lemma_with_index(v, level, j as u64, level);
            self.lemma_walk_visits(self.root, self.levels as nat, va, x);
            va
        }
    }

    /// A pruned table that maps nothing holds only its root, and the root is empty.
    pub proof fn lemma_empty(&self)
        requires
            self.wf(),
            self.pruned(),
            forall|va: u64| #[trigger] self@(va) is None,
        ensures
            self.frames() == Set::<u64>::empty().insert(self.spec_root()),
            self.empty(self.spec_root()),
    {
        assert forall|x: u64| #[trigger] self.nodes@.contains_key(x) implies x == self.root by {
            if x != self.root {
                let va = self.lemma_some_page(x);
            }
        }
        if !self.empty(self.root) {
            let va = self.lemma_some_page(self.root);
        }
        assert(self.frames() =~= Set::<u64>::empty().insert(self.root));
    }

    /// The walk of `va` from table `s`, at `ls`, in a memory `m` that holds the tree's frames with
    /// their entries, reads only well-formed entries of tables in `m` and reaches the tables that
    /// it reaches in the tree. It keeps the tables that it reads in any memory `n` that keeps
    /// every entry of the tree that references a table.
    proof fn lemma_supermap_from(
        &self,
        m: Map<u64, Seq<u64>>,
        n: Map<u64, Seq<u64>>,
        s: u64,
        ls: nat,
        va: u64,
        x: u64,
    )
        requires
            self.wf(),
            self.has_node(s, ls),
            self.contents().submap_of(m),
            self.keeps_links(n),
        ensures
            walk_wf::<F>(m, s, ls, va, self.max_leaf as nat, self.max_phys),
            visits::<F>(m, s, ls, va, x) == visits::<F>(self.contents(), s, ls, va, x),
            keeps_tables::<F>(m, n, s, ls, va),
        decreases ls,
    {
        let i = table_index(va, ls) as int;
        lemma_index(va, ls);
        assert(self.node_ok(s));
        self.lemma_entry(s, i);
        assert(m.contains_key(s) && m[s] == self.contents()[s]);
        if let Entry::Table { addr } = F::interp(self.contents()[s][i], ls) {
            self.lemma_supermap_from(m, n, addr, (ls - 1) as nat, va, x);
        }
    }

    /// Every memory that holds the tree's frames with their entries, whatever else it holds,
    /// reads only well-formed entries of tables in it in the walks from the root, and they reach
    /// the tables that they reach in the tree.
    pub proof fn lemma_supermap(&self, m: Map<u64, Seq<u64>>)
        requires
            self.wf(),
            self.contents().submap_of(m),
        ensures
            forall|va: u64| #[trigger]
                walk_wf::<F>(
                    m,
                    self.spec_root(),
                    self.spec_levels() as nat,
                    va,
                    self.spec_max_leaf() as nat,
                    self.spec_max_phys(),
                ),
            forall|va: u64, x: u64| #[trigger]
                visits::<F>(m, self.spec_root(), self.spec_levels() as nat, va, x) == visits::<F>(
                    self.contents(),
                    self.spec_root(),
                    self.spec_levels() as nat,
                    va,
                    x,
                ),
    {
        assert(self.keeps_links(self.contents()));
        assert forall|va: u64| #[trigger]
            walk_wf::<F>(
                m,
                self.root,
                self.levels as nat,
                va,
                self.max_leaf as nat,
                self.max_phys,
            ) by {
            self.lemma_supermap_from(m, self.contents(), self.root, self.levels as nat, va, 0);
        }
        assert forall|va: u64, x: u64| #[trigger]
            visits::<F>(m, self.root, self.levels as nat, va, x) == visits::<F>(
                self.contents(),
                self.root,
                self.levels as nat,
                va,
                x,
            ) by {
            self.lemma_supermap_from(m, self.contents(), self.root, self.levels as nat, va, x);
        }
    }

    /// A change from a memory that holds the tree's frames to one that holds those of tree `post`,
    /// which keeps every entry of the tree that references a table, keeps what hardware that walks
    /// the tables relies on ([`step_ok`]). With `post` the tree itself, that covers the changes
    /// that only add, write, or remove frames that the tree doesn't link.
    pub proof fn lemma_step_core(&self, post: Self, h: Seq<Map<u64, Seq<u64>>>, k: int)
        requires
            self.wf(),
            post.wf(),
            post.same_shape(self),
            0 <= k,
            k + 1 < h.len(),
            self.contents().submap_of(h[k]),
            post.contents().submap_of(h[k + 1]),
            self.keeps_links(post.contents()),
        ensures
            step_ok::<F>(
                h,
                k,
                self.spec_root(),
                self.spec_levels() as nat,
                self.spec_max_leaf() as nat,
                self.spec_max_phys(),
            ),
    {
        reveal(step_ok);
        let root = self.spec_root();
        let levels = self.spec_levels() as nat;
        assert(post.spec_root() == root && post.spec_levels() as nat == levels);
        assert forall|t: u64, i: int|
            self.nodes@.contains_key(t) && 0 <= i < 512 && F::interp(
                #[trigger] self.contents()[t][i],
                self.nodes@[t].level,
            ) is Table implies h[k + 1].contains_key(t) && h[k + 1][t][i]
            == self.contents()[t][i] by {
            assert(post.contents().contains_key(t));
            assert(h[k + 1].contains_key(t));
        }
        post.lemma_supermap(h[k + 1]);
        assert forall|va: u64| #[trigger]
            keeps_or_drops::<F>(h[k], h[k + 1], root, levels, root, levels, va) by {
            self.lemma_supermap_from(h[k], h[k + 1], root, levels, va, root);
            lemma_keeps_or_drops::<F>(h[k], h[k + 1], root, levels, root, levels, va);
        }
        assert forall|va: u64, t: u64| #[trigger]
            visits::<F>(h[k], root, levels, va, t) && unvisited::<F>(
                h[k + 1],
                root,
                levels,
                t,
            ) implies k + 2 < h.len() && h[k + 2] == h[k + 1].remove(t) by {
            self.lemma_supermap_from(h[k], h[k + 1], root, levels, va, t);
            lemma_keeps_visits::<F>(h[k], h[k + 1], root, levels, va, t);
            assert(visits::<F>(h[k + 1], root, levels, va, t));
        }
    }

    /// A change between two memories that both hold the tree's frames with their entries, as one
    /// that only adds, writes, or removes frames that the tree doesn't link, keeps what hardware
    /// that walks the tables relies on ([`step_ok`]).
    pub proof fn lemma_step_supermap(&self, h: Seq<Map<u64, Seq<u64>>>, k: int)
        requires
            self.wf(),
            0 <= k,
            k + 1 < h.len(),
            self.contents().submap_of(h[k]),
            self.contents().submap_of(h[k + 1]),
        ensures
            step_ok::<F>(
                h,
                k,
                self.spec_root(),
                self.spec_levels() as nat,
                self.spec_max_leaf() as nat,
                self.spec_max_phys(),
            ),
    {
        assert(self.keeps_links(self.contents()));
        self.lemma_step_core(*self, h, k);
    }

    /// The walk of `va` from table `s` keeps in `n` the tables that it reads in the tree, or drops
    /// table `t`, which is empty and which no walk reaches in `n`, if `n` holds the tree's frames
    /// with their entries but the entry that referenced `t`.
    proof fn lemma_unlink_keeps_from(&self, n: Map<u64, Seq<u64>>, t: u64, s: u64, ls: nat, va: u64)
        requires
            self.wf(),
            self.has_node(s, ls),
            self.nodes@.contains_key(t),
            t != self.root,
            self.empty(t),
            forall|x: u64| #[trigger]
                self.nodes@.contains_key(x) && x != self.nodes@[t].parent ==> n.contains_key(x)
                    && n[x] == self.contents()[x],
            n.contains_key(self.nodes@[t].parent),
            forall|j: int|
                0 <= j < 512 && j != self.nodes@[t].index ==> #[trigger] n[self.nodes@[t].parent][j]
                    == self.contents()[self.nodes@[t].parent][j],
            unvisited::<F>(n, self.root, self.levels as nat, t),
        ensures
            keeps_or_drops::<F>(self.contents(), n, self.root, self.levels as nat, s, ls, va),
        decreases ls,
    {
        let i = table_index(va, ls) as int;
        lemma_index(va, ls);
        assert(self.node_ok(s));
        assert(self.node_ok(t));
        self.lemma_entry(s, i);
        if let Entry::Table { addr } = F::interp(self.contents()[s][i], ls) {
            if s == self.nodes@[t].parent && i == self.nodes@[t].index {
                assert(addr == t);
                assert(empty_table::<F>(self.contents(), t, (ls - 1) as nat));
                assert(n.contains_key(t) && n[t] == self.contents()[t]);
            } else {
                assert(n[s][i] == self.contents()[s][i]);
                self.lemma_unlink_keeps_from(n, t, addr, (ls - 1) as nat, va);
            }
        }
    }

    /// Setting the entry that references table `t`, which is empty, to `entry`, which is absent,
    /// and then removing `t`, as `prune` does, keeps what hardware that walks the tables relies on
    /// ([`step_ok`]): the first change drops `t`, and the second removes it.
    pub(super) proof fn lemma_step_unlink(
        &self,
        post: Self,
        h: Seq<Map<u64, Seq<u64>>>,
        k: int,
        t: u64,
        entry: u64,
    )
        requires
            self.wf(),
            self.nodes@.contains_key(t),
            t != self.root,
            self.empty(t),
            absent::<F>(entry, self.nodes@[t].level + 1),
            post.mem.inv(),
            post.nodes@ == self.nodes@.remove(t),
            post.root == self.root,
            post.levels == self.levels,
            post.max_leaf == self.max_leaf,
            post.max_phys == self.max_phys,
            0 <= k,
            k + 2 < h.len(),
            h[k] == self.contents(),
            h[k + 1] == self.contents().insert(
                self.nodes@[t].parent,
                self.contents()[self.nodes@[t].parent].update(self.nodes@[t].index as int, entry),
            ),
            h[k + 2] == h[k + 1].remove(t),
            post.contents() == h[k + 2],
        ensures
            post.wf(),
            step_ok::<F>(
                h,
                k,
                self.spec_root(),
                self.spec_levels() as nat,
                self.spec_max_leaf() as nat,
                self.spec_max_phys(),
            ),
            step_ok::<F>(
                h,
                k + 1,
                self.spec_root(),
                self.spec_levels() as nat,
                self.spec_max_leaf() as nat,
                self.spec_max_phys(),
            ),
    {
        let root = self.root;
        let levels = self.levels as nat;
        let p = self.nodes@[t].parent;
        self.lemma_unlink(post, t, entry);
        assert(post.contents().submap_of(h[k + 1]));
        post.lemma_supermap(h[k + 1]);
        assert(post.spec_root() == root && post.spec_levels() as nat == levels);
        assert(self.spec_root() == root && self.spec_levels() as nat == levels);
        assert forall|va: u64| !#[trigger] visits::<F>(h[k + 1], root, levels, va, t) by {
            if visits::<F>(post.contents(), root, levels, va, t) {
                post.lemma_visits_level(root, levels, va, t);
            }
        }
        assert(self.node_ok(t));
        assert(self.contents().contains_key(p));
        reveal(step_ok);
        assert forall|va: u64| #[trigger]
            keeps_or_drops::<F>(h[k], h[k + 1], root, levels, root, levels, va) by {
            self.lemma_unlink_keeps_from(h[k + 1], t, root, levels, va);
        }
        assert forall|va: u64, x: u64| #[trigger]
            visits::<F>(h[k], root, levels, va, x) && unvisited::<F>(
                h[k + 1],
                root,
                levels,
                x,
            ) implies k + 2 < h.len() && h[k + 2] == h[k + 1].remove(x) by {
            if x != t {
                assert(visits::<F>(post.contents(), root, levels, va, x));
                assert(visits::<F>(h[k + 1], root, levels, va, x));
            }
        }
        post.lemma_step_supermap(h, k + 1);
    }

    /// A synced table's change that writes one entry and keeps every entry that references a
    /// table, into `post`, leaves the history disciplined from the table's current memory.
    pub(super) proof fn lemma_disciplined_write(&self, post: Self)
        requires
            self.wf(),
            self.synced(),
            post.wf(),
            post.same_shape(self),
            post.history() == self.history().push(post.contents()),
            self.keeps_links(post.contents()),
        ensures
            disciplined::<F>(
                post.history(),
                self.history().len() - 1,
                self.spec_root(),
                self.spec_levels() as nat,
                self.spec_max_leaf() as nat,
                self.spec_max_phys(),
            ),
    {
        let s = self.history().len() - 1;
        self.lemma_disciplined_start();
        self.lemma_step_core(post, post.history(), s);
        lemma_disciplined_extend::<F>(
            self.history(),
            s,
            post.history(),
            self.spec_root(),
            self.spec_levels() as nat,
            self.spec_max_leaf() as nat,
            self.spec_max_phys(),
        );
    }

    /// A change that adopts frame `child` (`adopted`, which ends with `allocated`), fills it
    /// (`filled`), and then writes one entry that keeps every entry that references a table, into
    /// `post`, as `split` makes it: until the write, every memory holds the tree's frames with
    /// their entries, and a synced table's history stays disciplined and growing from its current
    /// memory.
    pub(super) proof fn lemma_steps_link(
        &self,
        post: Self,
        child: u64,
        allocated: Map<u64, Seq<u64>>,
        adopted: Seq<Map<u64, Seq<u64>>>,
        filled: Seq<Map<u64, Seq<u64>>>,
    )
        requires
            self.wf(),
            post.wf(),
            post.same_shape(self),
            allocated.remove(child) == self.contents(),
            adopted == self.history().push(allocated),
            filled.len() == adopted.len() + 512,
            filled.subrange(0, adopted.len() as int) == adopted,
            forall|k: int|
                adopted.len() <= k < filled.len() ==> allocated.remove(child).submap_of(
                    #[trigger] filled[k],
                ),
            forall|k: int|
                adopted.len() <= k < filled.len() ==> #[trigger] filled[k].dom() == allocated.dom(),
            post.contents().dom() == allocated.dom(),
            post.history() == filled.push(post.contents()),
            self.keeps_links(post.contents()),
        ensures
            steps(self.history(), post.history(), self.contents(), post.contents()),
            self.synced() ==> disciplined::<F>(
                post.history(),
                self.history().len() - 1,
                self.spec_root(),
                self.spec_levels() as nat,
                self.spec_max_leaf() as nat,
                self.spec_max_phys(),
            ),
            self.synced() ==> growing(post.history(), self.history().len() - 1),
    {
        let n = self.history().len();
        let h = post.history();
        assert forall|k: int| n <= k < h.len() - 1 implies self.contents().submap_of(
            #[trigger] h[k],
        ) by {
            assert(h[k] == filled[k]);
            if k == n {
                assert(filled[k] == adopted[k]);
            }
        }
        assert forall|k: int| 0 <= k < n implies #[trigger] h[k] == self.history()[k] by {
            assert(filled[k] == adopted[k]);
        }
        assert(h.subrange(0, n as int) =~= self.history());
        // Each change but the link only adds or fills the new frame; the link keeps the tables.
        if self.synced() {
            self.lemma_disciplined_start();
            assert forall|k: int| n - 1 <= k < h.len() - 1 implies #[trigger] step_ok::<F>(
                h,
                k,
                self.spec_root(),
                self.spec_levels() as nat,
                self.spec_max_leaf() as nat,
                self.spec_max_phys(),
            ) by {
                if k < h.len() - 2 {
                    if k == n - 1 {
                        assert(h[k] == self.history()[k]);
                    }
                    self.lemma_step_supermap(h, k);
                } else {
                    self.lemma_step_core(post, h, k);
                }
            }
            lemma_disciplined_extend::<F>(
                self.history(),
                n - 1,
                h,
                self.spec_root(),
                self.spec_levels() as nat,
                self.spec_max_leaf() as nat,
                self.spec_max_phys(),
            );
            // Adopting `child` adds it, and filling it and linking it keep the frames.
            assert forall|j: int| n - 1 <= j < h.len() - 1 implies #[trigger] h[j].dom() <= h[j
                + 1].dom() by {
                if j == n - 1 {
                    assert(h[j] == self.history()[j]);
                    assert(h[j + 1] == allocated) by {
                        assert(filled[j + 1] == adopted[j + 1]);
                    }
                } else if j < filled.len() - 1 {
                    assert(h[j] == filled[j] && h[j + 1] == filled[j + 1]);
                    if j == n {
                        assert(filled[j] == adopted[j]);
                    }
                } else {
                    assert(h[j] == filled[j] && h[j + 1] == post.contents());
                }
            }
        }
    }

    /// A table whose last memory is the current one has a history that's disciplined from there.
    pub proof fn lemma_disciplined_start(&self)
        requires
            self.wf(),
            self.synced(),
        ensures
            disciplined::<F>(
                self.history(),
                self.history().len() - 1,
                self.spec_root(),
                self.spec_levels() as nat,
                self.spec_max_leaf() as nat,
                self.spec_max_phys(),
            ),
    {
        reveal(disciplined);
        assert forall|va: u64| #[trigger]
            walk_wf::<F>(
                self.history()[self.history().len() - 1],
                self.root,
                self.levels as nat,
                va,
                self.max_leaf as nat,
                self.max_phys,
            ) by {
            self.lemma_walk_wf(va);
        }
    }

    /// The root table is one of the tables.
    pub proof fn lemma_root_frame(&self)
        requires
            self.wf(),
        ensures
            self.frames().contains(self.spec_root()),
    {
    }

    /// Every frame that holds a table is at an aligned address below the tables' bound, which is
    /// at most 2^52.
    pub proof fn lemma_frames_ok(&self)
        requires
            self.wf(),
        ensures
            self.spec_max_phys() <= MAX_PHYS,
            forall|t: u64| #[trigger]
                self.frames().contains(t) ==> t % 0x1000 == 0 && t < self.spec_max_phys(),
    {
        assert forall|t: u64| #[trigger] self.frames().contains(t) implies t % 0x1000 == 0 && t
            < self.spec_max_phys() by {
            assert(self.nodes@.contains_key(t));
            assert(self.node_ok(t));
        }
    }
}

} // verus!
