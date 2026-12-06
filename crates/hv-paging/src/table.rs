// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Page tables: a tree of tables in a [`TableMem`], whose view is the walk that hardware does.

use core::marker::PhantomData;
use vstd::prelude::*;

use crate::format::{Entry, Format};
use crate::mem::{FrameAlloc, TableMem};

#[cfg(verus_only)]
use crate::format::{MAX_PHYS, encodable, page_size};
#[cfg(verus_only)]
use hv_hwspec::table::table_index;

#[cfg(verus_keep_ghost)]
pub mod proofs;
mod range;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Why a page table can't change as asked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The allocator has no frame left for a table.
    OutOfMemory,
    /// A page or a table is already where the new page would go.
    Occupied,
}

/// A page that a walk finds: its physical address, the level of the entry that maps it, and its
/// attributes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Leaf<A> {
    pub addr: u64,
    pub level: u64,
    pub attrs: A,
}

/// The bookkeeping of a table in the tree: its level and the entry that references it, `index` in
/// the table at `parent` (ghost state; the root's parent is meaningless).
pub struct Node {
    pub level: nat,
    pub parent: u64,
    pub index: nat,
}

/// A page table of format `F`: `levels` levels of tables in `M`, with pages at levels 1 to
/// `max_leaf`, and every table and page below `max_phys`.
pub struct PageTable<F: Format, M: TableMem> {
    mem: M,
    root: u64,
    levels: u64,
    max_leaf: u64,
    max_phys: u64,
    // Ghost state: plain builds erase every read of it.
    #[allow(dead_code)]
    nodes: Ghost<Map<u64, Node>>,
    format: PhantomData<F>,
}

/// The index of the entry that translates `va` in a table at `level`.
pub fn index(va: u64, level: u64) -> (i: u64)
    requires
        1 <= level <= 5,
    ensures
        i == table_index(va, level as nat),
        i < 512,
{
    let shift = 12 + 9 * (level - 1);
    let i = (va >> shift) & 0x1ff;
    proof {
        assert((va >> shift) & 0x1ff <= 0x1ff) by (bit_vector);
    }
    i
}

/// Sets every entry of the table at `frame`, a table at `level`, to `Absent`. Every memory that it
/// goes through holds the other frames as they were.
fn clear<F: Format, M: TableMem>(mem: &mut M, frame: u64, level: u64)
    requires
        old(mem).inv(),
        old(mem).contents().contains_key(frame),
        old(mem).contents()[frame].len() == 512,
        1 <= level <= 5,
    ensures
        final(mem).inv(),
        final(mem).contents().dom() == old(mem).contents().dom(),
        final(mem).contents()[frame].len() == 512,
        forall|f: u64|
            f != frame && #[trigger] old(mem).contents().contains_key(f)
                ==> final(mem).contents()[f] == old(mem).contents()[f],
        forall|i: int|
            0 <= i < 512 ==> spec::absent::<F>(
                #[trigger] final(mem).contents()[frame][i],
                level as nat,
            ),
        final(mem).history().len() == old(mem).history().len() + 512,
        final(mem).history().subrange(0, old(mem).history().len() as int) == old(mem).history(),
        final(mem).history().last() == final(mem).contents(),
        forall|k: int|
            old(mem).history().len() <= k < final(mem).history().len() ==> old(
                mem,
            ).contents().remove(frame).submap_of(#[trigger] final(mem).history()[k]),
        forall|k: int|
            old(mem).history().len() <= k < final(mem).history().len()
                ==> #[trigger] final(mem).history()[k].dom() == old(mem).contents().dom(),
{
    let ghost before = mem.contents();
    let ghost start = mem.history();
    let absent = F::encode(Entry::Absent, level);
    let mut i: u64 = 0;
    while i < 512
        invariant
            mem.inv(),
            i <= 512,
            1 <= level <= 5,
            spec::absent::<F>(absent, level as nat),
            before == old(mem).contents(),
            before.contains_key(frame),
            mem.contents().dom() == before.dom(),
            mem.contents()[frame].len() == 512,
            forall|f: u64|
                f != frame && #[trigger] before.contains_key(f) ==> mem.contents()[f] == before[f],
            forall|j: int| 0 <= j < i ==> #[trigger] mem.contents()[frame][j] == absent,
            start == old(mem).history(),
            mem.history().len() == start.len() + i,
            forall|k: int| 0 <= k < start.len() ==> #[trigger] mem.history()[k] == start[k],
            i > 0 ==> mem.history().last() == mem.contents(),
            forall|k: int|
                start.len() <= k < mem.history().len() ==> before.remove(frame).submap_of(
                    #[trigger] mem.history()[k],
                ),
            forall|k: int|
                start.len() <= k < mem.history().len() ==> #[trigger] mem.history()[k].dom()
                    == before.dom(),
        decreases 512 - i,
    {
        mem.write(frame, i, absent);
        i += 1;
    }
    proof {
        assert(mem.history().subrange(0, start.len() as int) =~= start);
    }
}

/// Sets entry `j` of the table at `frame`, a table at `level`, to map the page at `addr` plus `j`
/// pages of the size that entries at `level` map, with `attrs`: the pages that cover the page at
/// `addr` one level up. Every memory that it goes through holds the other frames as they were.
fn fill<F: Format, M: TableMem>(mem: &mut M, frame: u64, level: u64, addr: u64, attrs: F::Attrs)
    requires
        old(mem).inv(),
        old(mem).contents().contains_key(frame),
        old(mem).contents()[frame].len() == 512,
        1 <= level <= 2,
        addr as nat % page_size(level as nat + 1) == 0,
        addr + page_size(level as nat + 1) <= MAX_PHYS,
        F::attrs_wf(attrs),
    ensures
        final(mem).inv(),
        final(mem).contents().dom() == old(mem).contents().dom(),
        final(mem).contents()[frame].len() == 512,
        forall|f: u64|
            f != frame && #[trigger] old(mem).contents().contains_key(f)
                ==> final(mem).contents()[f] == old(mem).contents()[f],
        forall|j: int|
            0 <= j < 512 ==> F::wf(#[trigger] final(mem).contents()[frame][j], level as nat)
                && F::interp(final(mem).contents()[frame][j], level as nat) == (Entry::Page {
                addr: (addr + j * page_size(level as nat)) as u64,
                attrs,
            }),
        final(mem).history().len() == old(mem).history().len() + 512,
        final(mem).history().subrange(0, old(mem).history().len() as int) == old(mem).history(),
        final(mem).history().last() == final(mem).contents(),
        forall|k: int|
            old(mem).history().len() <= k < final(mem).history().len() ==> old(
                mem,
            ).contents().remove(frame).submap_of(#[trigger] final(mem).history()[k]),
        forall|k: int|
            old(mem).history().len() <= k < final(mem).history().len()
                ==> #[trigger] final(mem).history()[k].dom() == old(mem).contents().dom(),
{
    let ghost before = mem.contents();
    let ghost start = mem.history();
    let size: u64 = if level == 1 {
        0x1000
    } else {
        0x20_0000
    };
    let mut j: u64 = 0;
    while j < 512
        invariant
            mem.inv(),
            j <= 512,
            1 <= level <= 2,
            size == page_size(level as nat),
            addr as nat % page_size(level as nat + 1) == 0,
            addr + page_size(level as nat + 1) <= MAX_PHYS,
            F::attrs_wf(attrs),
            before == old(mem).contents(),
            before.contains_key(frame),
            mem.contents().dom() == before.dom(),
            mem.contents()[frame].len() == 512,
            forall|f: u64|
                f != frame && #[trigger] before.contains_key(f) ==> mem.contents()[f] == before[f],
            forall|k: int|
                0 <= k < j ==> F::wf(#[trigger] mem.contents()[frame][k], level as nat)
                    && F::interp(mem.contents()[frame][k], level as nat) == (Entry::Page {
                    addr: (addr + k * size) as u64,
                    attrs,
                }),
            start == old(mem).history(),
            mem.history().len() == start.len() + j,
            forall|k: int| 0 <= k < start.len() ==> #[trigger] mem.history()[k] == start[k],
            j > 0 ==> mem.history().last() == mem.contents(),
            forall|k: int|
                start.len() <= k < mem.history().len() ==> before.remove(frame).submap_of(
                    #[trigger] mem.history()[k],
                ),
            forall|k: int|
                start.len() <= k < mem.history().len() ==> #[trigger] mem.history()[k].dom()
                    == before.dom(),
        decreases 512 - j,
    {
        proof {
            proofs::lemma_sub_page(addr as nat, level as nat + 1, j as int);
        }
        let page = F::encode(Entry::Page { addr: addr + j * size, attrs }, level);
        mem.write(frame, j, page);
        j += 1;
    }
    proof {
        assert(mem.history().subrange(0, start.len() as int) =~= start);
    }
}

/// Frames for the tables that a map adds, which it takes from its allocator before it changes any
/// table, so that it can't run out midway: a map that fails changes nothing.
struct Reserve {
    frames: [u64; 4],
    len: usize,
}

impl Reserve {
    /// Hands out the last frame that the reserve holds.
    fn pop(&mut self) -> (f: u64)
        requires
            0 < old(self).len <= 4,
        ensures
            final(self).len == old(self).len - 1,
            final(self).held() == old(self).held().drop_last(),
            f == old(self).held().last(),
    {
        self.len -= 1;
        proof {
            assert(self.held() =~= old(self).held().drop_last());
        }
        self.frames[self.len]
    }

    /// Gives every frame that the reserve holds back to `alloc`.
    fn release<A: FrameAlloc>(&mut self, alloc: &mut A)
        requires
            old(alloc).inv(),
            old(self).len <= 4,
            old(self).held().no_duplicates(),
            old(self).held().to_set() <= old(alloc).used(),
        ensures
            final(alloc).inv(),
            final(alloc).used() == old(alloc).used().difference(old(self).held().to_set()),
    {
        while self.len > 0
            invariant
                alloc.inv(),
                self.len <= 4,
                self.held().no_duplicates(),
                self.held().to_set() <= alloc.used(),
                self.held().to_set() <= old(self).held().to_set(),
                alloc.used() == old(alloc).used().difference(old(self).held().to_set()).union(
                    self.held().to_set(),
                ),
            decreases self.len,
        {
            let ghost before = self.held();
            let f = self.pop();
            proof {
                proofs::lemma_drop_last_set(before);
            }
            alloc.release(f);
            proof {
                assert(alloc.used() =~= old(alloc).used().difference(
                    old(self).held().to_set(),
                ).union(self.held().to_set()));
            }
        }
        proof {
            self.held().to_set_ensures();
            assert(self.held().to_set() =~= Set::<u64>::empty());
            assert(alloc.used() =~= old(alloc).used().difference(old(self).held().to_set()));
        }
    }
}

/// `n` frames for tables from `alloc`, each below `max_phys`, or none if it runs out.
fn take<A: FrameAlloc>(alloc: &mut A, n: usize, max_phys: u64) -> (r: Result<Reserve, Error>)
    requires
        old(alloc).inv(),
        n <= 4,
    ensures
        final(alloc).inv(),
        match r {
            Ok(reserve) => {
                &&& reserve.len == n
                &&& reserve.held().no_duplicates()
                &&& forall|j: int|
                    0 <= j < n ==> {
                        &&& #[trigger] reserve.held()[j] % 0x1000 == 0
                        &&& reserve.held()[j] < max_phys
                        &&& !old(alloc).used().contains(reserve.held()[j])
                    }
                &&& final(alloc).used() == old(alloc).used().union(reserve.held().to_set())
            },
            Err(e) => e == Error::OutOfMemory && final(alloc).used() == old(alloc).used(),
        },
{
    let mut reserve = Reserve { frames: [0;4], len: 0 };
    proof {
        reserve.held().to_set_ensures();
        assert(reserve.held().to_set() =~= Set::<u64>::empty());
    }
    while reserve.len < n
        invariant
            alloc.inv(),
            n <= 4,
            reserve.len <= n,
            reserve.held().no_duplicates(),
            forall|j: int|
                0 <= j < reserve.len ==> {
                    &&& #[trigger] reserve.held()[j] % 0x1000 == 0
                    &&& reserve.held()[j] < max_phys
                    &&& !old(alloc).used().contains(reserve.held()[j])
                },
            alloc.used() == old(alloc).used().union(reserve.held().to_set()),
        decreases n - reserve.len,
    {
        let ghost before = reserve.held();
        match alloc.alloc() {
            Some(f) => {
                if f >= max_phys {
                    alloc.release(f);
                    proof {
                        assert(alloc.used() =~= old(alloc).used().union(before.to_set()));
                        proofs::lemma_disjoint_set(before, old(alloc).used());
                    }
                    reserve.release(alloc);
                    return Err(Error::OutOfMemory);
                }
                reserve.frames[reserve.len] = f;
                reserve.len += 1;
                proof {
                    assert(reserve.held() =~= before.push(f));
                    proofs::lemma_push_set(before, f);
                }
            },
            None => {
                proof {
                    proofs::lemma_disjoint_set(before, old(alloc).used());
                }
                reserve.release(alloc);
                return Err(Error::OutOfMemory);
            },
        }
    }
    Ok(reserve)
}

impl<F: Format, M: TableMem> PageTable<F, M> {
    /// An empty page table in `mem`, which holds no frame yet, with its root from `alloc`.
    pub fn new<A: FrameAlloc>(
        mem: M,
        alloc: &mut A,
        levels: u64,
        max_leaf: u64,
        max_phys: u64,
    ) -> (r: Result<Self, Error>)
        requires
            mem.inv(),
            mem.contents().dom() =~= Set::empty(),
            old(alloc).inv(),
            1 <= max_leaf <= 3,
            max_leaf <= levels <= 5,
            max_phys <= MAX_PHYS,
        ensures
            final(alloc).inv(),
            r matches Ok(t) ==> {
                &&& t.wf()
                &&& t.pruned()
                &&& t.spec_levels() == levels
                &&& t.spec_max_leaf() == max_leaf
                &&& t.spec_max_phys() == max_phys
                &&& forall|va: u64| #[trigger] t@(va) is None
                &&& t.frames() == Set::empty().insert(t.spec_root())
                &&& final(alloc).used() == old(alloc).used().insert(t.spec_root())
                &&& !old(alloc).used().contains(t.spec_root())
                &&& 0 < t.history().len()
                &&& t.history().last() == t.contents()
            },
            r is Err ==> final(alloc).used() == old(alloc).used(),
    {
        let mut mem = mem;
        let root = match alloc.alloc() {
            Some(f) => f,
            None => return Err(Error::OutOfMemory),
        };
        if root >= max_phys {
            alloc.release(root);
            proof {
                assert(alloc.used() =~= old(alloc).used());
            }
            return Err(Error::OutOfMemory);
        }
        mem.adopt(root);
        clear::<F, M>(&mut mem, root, levels);
        let table = PageTable {
            mem,
            root,
            levels,
            max_leaf,
            max_phys,
            nodes: Ghost(
                Map::empty().insert(root, Node { level: levels as nat, parent: 0, index: 0 }),
            ),
            format: PhantomData,
        };
        proof {
            proofs::lemma_new(table);
        }
        Ok(table)
    }

    /// The physical address of the root table, which lies below `max_phys`, as every table does.
    pub fn root(&self) -> (root: u64)
        ensures
            root == self.spec_root(),
            self.wf() ==> root % 0x1000 == 0 && root < self.spec_max_phys(),
    {
        proof {
            if self.wf() {
                assert(self.node_ok(self.root));
            }
        }
        self.root
    }

    /// The highest level whose entries may map pages.
    pub fn max_leaf(&self) -> (max_leaf: u64)
        ensures
            max_leaf == self.spec_max_leaf(),
    {
        self.max_leaf
    }

    /// The bound on the physical addresses of tables and pages.
    pub fn max_phys(&self) -> (max_phys: u64)
        ensures
            max_phys == self.spec_max_phys(),
    {
        self.max_phys
    }

    /// The page that maps `va`, if any.
    pub fn lookup(&self, va: u64) -> (leaf: Option<Leaf<F::Attrs>>)
        requires
            self.wf(),
        ensures
            leaf == self@(va),
    {
        let mut table = self.root;
        let mut level = self.levels;
        loop
            invariant
                self.wf(),
                1 <= level <= self.levels,
                self.has_node(table, level as nat),
                spec::walk::<F>(self.contents(), table, level as nat, va) == self@(va),
            decreases level,
        {
            let i = index(va, level);
            let entry = self.mem.read(table, i);
            proof {
                self.lemma_entry(table, i as int);
            }
            match F::decode(entry, level) {
                Entry::Absent => return None,
                Entry::Page { addr, attrs } => return Some(Leaf { addr, level, attrs }),
                Entry::Table { addr } => {
                    table = addr;
                    level -= 1;
                },
            }
        }
    }

    /// Whether some address in the page at `level` that holds `va` maps a page. The table is
    /// pruned, so that's whether the walk of `va` meets an entry that isn't absent by `level`: it
    /// reads one entry per level at most.
    pub fn maps_any(&self, va: u64, level: u64) -> (r: bool)
        requires
            self.wf(),
            self.pruned(),
            1 <= level <= self.spec_levels(),
        ensures
            r == exists|v: u64|
                spec::same_page(v, va, level as nat, self.spec_levels() as nat) && #[trigger] self@(
                    v,
                ) is Some,
    {
        let mut table = self.root;
        let mut l = self.levels;
        loop
            invariant
                self.wf(),
                self.pruned(),
                1 <= level <= l <= self.levels,
                self.has_node(table, l as nat),
                spec::visits::<F>(self.contents(), self.root, self.levels as nat, va, table),
            decreases l,
        {
            let i = index(va, l);
            let entry = self.mem.read(table, i);
            proof {
                self.lemma_entry(table, i as int);
            }
            match F::decode(entry, l) {
                Entry::Absent => {
                    proof {
                        assert forall|v: u64|
                            spec::same_page(
                                v,
                                va,
                                level as nat,
                                self.levels as nat,
                            ) implies #[trigger] self@(v) is None by {
                            self.lemma_uses(va, table, v);
                            assert(spec::same_page(v, va, l as nat, self.levels as nat));
                            self.lemma_walk_visits(self.root, self.levels as nat, v, table);
                        }
                    }
                    return false;
                },
                Entry::Page { .. } => {
                    proof {
                        self.lemma_walk_visits(self.root, self.levels as nat, va, table);
                        assert(spec::same_page(va, va, level as nat, self.levels as nat));
                        assert(self@(va) is Some);
                    }
                    return true;
                },
                Entry::Table { addr } => {
                    if l == level {
                        proof {
                            assert(self.node_ok(addr));
                            let v = self.lemma_some_page(addr);
                            self.lemma_visits_parent(self.root, self.levels as nat, v, addr);
                            self.lemma_uses(va, table, v);
                            assert(self@(v) is Some);
                        }
                        return true;
                    }
                    proof {
                        self.lemma_visits_next(self.root, self.levels as nat, va, table, addr);
                    }
                    table = addr;
                    l -= 1;
                },
            }
        }
    }

    /// The table at `level` that the walk of `va` reaches, once the tables that it needs on the
    /// way are added, with frames from `alloc`. It takes every frame that it needs before it
    /// adds any table, so if a page is in the way, it fails with `Occupied`, and if it can't
    /// allocate the tables, with `OutOfMemory`, and either way it changes nothing. It also changes
    /// nothing unless the entry for `va` in the table that it returns is absent. The view is
    /// unchanged, and so is every slot but those that the new tables take.
    fn reach<A: FrameAlloc>(&mut self, alloc: &mut A, va: u64, level: u64) -> (r: Result<
        u64,
        Error,
    >)
        requires
            old(self).wf(),
            old(alloc).inv(),
            old(self).frames() <= old(alloc).used(),
            1 <= level <= old(self).spec_levels(),
        ensures
            final(self).wf(),
            final(self).same_shape(old(self)),
            final(alloc).inv(),
            final(self).frames() <= final(alloc).used(),
            final(alloc).used().difference(final(self).frames()) == old(alloc).used().difference(
                old(self).frames(),
            ),
            forall|v: u64| #[trigger] final(self)@(v) == old(self)@(v),
            old(self).pruned() ==> final(self).pruned_but(va),
            forall|v: u64, l: nat| #[trigger]
                old(self).slot(v, l) && !(level < l && spec::same_page(
                    v,
                    va,
                    l,
                    old(self).spec_levels() as nat,
                )) ==> final(self).slot(v, l),
            r matches Ok(t) ==> final(self).has_node(t, level as nat) && spec::visits::<F>(
                final(self).contents(),
                final(self).spec_root(),
                final(self).spec_levels() as nat,
                va,
                t,
            ),
            r == Err::<u64, Error>(Error::Occupied) ==> old(self)@(va) is Some,
            r is Err ==> *final(self) == *old(self) && final(alloc).used() == old(alloc).used(),
            r matches Ok(t) && !(F::interp(
                final(self).contents()[t][table_index(va, level as nat) as int],
                level as nat,
            ) is Absent) ==> *final(self) == *old(self) && final(alloc).used() == old(alloc).used(),
            old(self).keeps_links(final(self).contents()),
            forall|x: u64| #[trigger]
                old(self).nodes@.contains_key(x) ==> final(self).nodes@.contains_key(x)
                    && final(self).nodes@[x] == old(self).nodes@[x],
            old(self).history().len() <= final(self).history().len(),
            forall|k: int|
                0 <= k < old(self).history().len() ==> #[trigger] final(self).history()[k] == old(
                    self,
                ).history()[k],
            forall|k: int, v: u64|
                old(self).history().len() <= k < final(self).history().len()
                    ==> #[trigger] spec::walk::<F>(
                    final(self).history()[k],
                    old(self).spec_root(),
                    old(self).spec_levels() as nat,
                    v,
                ) == old(self)@(v),
            old(self).synced() ==> final(self).synced(),
            old(self).synced() ==> spec::disciplined::<F>(
                final(self).history(),
                old(self).history().len() - 1,
                old(self).spec_root(),
                old(self).spec_levels() as nat,
                old(self).spec_max_leaf() as nat,
                old(self).spec_max_phys(),
            ),
            old(self).synced() ==> spec::growing(
                final(self).history(),
                old(self).history().len() - 1,
            ),
    {
        let mut table = self.root;
        let mut l = self.levels;
        let mut reserve = Reserve { frames: [0;4], len: 0 };
        let ghost mut taken = false;
        proof {
            reserve.held().to_set_ensures();
            assert(reserve.held().to_set() =~= Set::<u64>::empty());
            if self.synced() {
                self.lemma_disciplined_start();
            }
        }
        while l > level
            invariant
                self.wf(),
                self.same_shape(old(self)),
                alloc.inv(),
                self.frames() <= alloc.used(),
                1 <= level <= l <= self.levels,
                self.has_node(table, l as nat),
                spec::visits::<F>(self.contents(), self.root, self.levels as nat, va, table),
                forall|v: u64| #[trigger] self@(v) == old(self)@(v),
                old(self).pruned() ==> self.pruned_but(va),
                old(self).keeps_links(self.contents()),
                forall|x: u64| #[trigger]
                    old(self).nodes@.contains_key(x) ==> self.nodes@.contains_key(x)
                        && self.nodes@[x] == old(self).nodes@[x],
                forall|v: u64, k: nat| #[trigger]
                    old(self).slot(v, k) && !(level < k && spec::same_page(
                        v,
                        va,
                        k,
                        self.levels as nat,
                    )) ==> self.slot(v, k),
                reserve.len <= 4,
                reserve.held().no_duplicates(),
                forall|j: int|
                    0 <= j < reserve.len ==> {
                        &&& #[trigger] reserve.held()[j] % 0x1000 == 0
                        &&& reserve.held()[j] < self.max_phys
                        &&& !self.nodes@.contains_key(reserve.held()[j])
                        &&& !old(alloc).used().contains(reserve.held()[j])
                    },
                alloc.used().difference(self.frames()) == old(alloc).used().difference(
                    old(self).frames(),
                ).union(reserve.held().to_set()),
                !taken ==> reserve.len == 0 && *self == *old(self) && alloc.used() == old(
                    alloc,
                ).used(),
                taken ==> reserve.len == l - level && forall|j: int|
                    0 <= j < 512 ==> #[trigger] spec::absent::<F>(
                        self.contents()[table][j],
                        l as nat,
                    ),
                old(self).history().len() <= self.history().len(),
                forall|k: int|
                    0 <= k < old(self).history().len() ==> #[trigger] self.history()[k] == old(
                        self,
                    ).history()[k],
                forall|k: int, v: u64|
                    old(self).history().len() <= k < self.history().len()
                        ==> #[trigger] spec::walk::<F>(
                        self.history()[k],
                        self.root,
                        self.levels as nat,
                        v,
                    ) == old(self)@(v),
                old(self).synced() ==> self.synced(),
                old(self).synced() ==> spec::disciplined::<F>(
                    self.history(),
                    old(self).history().len() - 1,
                    old(self).spec_root(),
                    old(self).spec_levels() as nat,
                    old(self).spec_max_leaf() as nat,
                    old(self).spec_max_phys(),
                ),
                old(self).synced() ==> spec::growing(self.history(), old(self).history().len() - 1),
            decreases l,
        {
            let i = index(va, l);
            let entry = self.mem.read(table, i);
            proof {
                self.lemma_entry(table, i as int);
                if taken {
                    assert(spec::absent::<F>(self.contents()[table][i as int], l as nat));
                }
            }
            match F::decode(entry, l) {
                Entry::Page { .. } => {
                    proof {
                        self.lemma_walk_visits(self.root, self.levels as nat, va, table);
                        assert(self@(va) is Some);
                    }
                    return Err(Error::Occupied);
                },
                Entry::Table { addr: next } => {
                    proof {
                        self.lemma_visits_next(self.root, self.levels as nat, va, table, next);
                    }
                    table = next;
                },
                Entry::Absent => {
                    if reserve.len == 0 {
                        reserve = take(alloc, (l - level) as usize, self.max_phys)?;
                        proof {
                            taken = true;
                            proofs::lemma_fresh_set(reserve.held(), old(alloc).used());
                            assert forall|j: int|
                                0 <= j < reserve.len implies !self.nodes@.contains_key(
                                #[trigger] reserve.held()[j],
                            ) by {
                                assert(!old(alloc).used().contains(reserve.held()[j]));
                            }
                            assert(alloc.used().difference(self.frames()) =~= old(
                                alloc,
                            ).used().difference(old(self).frames()).union(reserve.held().to_set()));
                        }
                    }
                    let ghost pre = *self;
                    let ghost held = reserve.held();
                    let child = reserve.pop();
                    proof {
                        proofs::lemma_drop_last_set(held);
                    }
                    self.mem.adopt(child);
                    let ghost allocated = self.mem.contents();
                    let ghost adopted = self.mem.history();
                    clear::<F, M>(&mut self.mem, child, l - 1);
                    let ghost cleared = self.mem.history();
                    let link = F::encode(Entry::Table { addr: child }, l);
                    self.mem.write(table, i, link);
                    self.nodes = Ghost(
                        self.nodes@.insert(
                            child,
                            Node { level: (l - 1) as nat, parent: table, index: i as nat },
                        ),
                    );
                    proof {
                        assert forall|x: u64| #[trigger]
                            pre.nodes@.contains_key(x) && x != table implies self.contents()[x]
                            == pre.contents()[x] by {
                            assert(pre.node_ok(x));
                            assert(allocated.contains_key(x));
                        }
                        assert(pre.node_ok(table));
                        assert(allocated.contains_key(table));
                        assert(self.contents().dom() =~= pre.contents().dom().insert(child));
                        pre.lemma_write_link(*self, table, i as int, link, child);
                        pre.lemma_write_slots(*self, table, i as int, link);
                        assert forall|v: u64, k: nat| #[trigger]
                            old(self).slot(v, k) && !(level < k && spec::same_page(
                                v,
                                va,
                                k,
                                self.levels as nat,
                            )) implies self.slot(v, k) by {
                            pre.lemma_uses(va, table, v);
                        }
                        assert(self.frames() =~= pre.frames().insert(child));
                        assert(held.to_set().contains(child));
                        assert(!old(alloc).used().contains(child)) by {
                            assert(child == held[held.len() - 1]);
                        }
                        assert(alloc.used().difference(pre.frames()).contains(child));
                        assert forall|x: u64| #[trigger]
                            alloc.used().difference(self.frames()).contains(x) == old(
                                alloc,
                            ).used().difference(old(self).frames()).union(
                                reserve.held().to_set(),
                            ).contains(x) by {
                            assert(alloc.used().difference(pre.frames()).contains(x) == old(
                                alloc,
                            ).used().difference(old(self).frames()).union(held.to_set()).contains(
                                x,
                            ));
                        }
                        assert(alloc.used().difference(self.frames()) =~= old(
                            alloc,
                        ).used().difference(old(self).frames()).union(reserve.held().to_set()));
                        assert forall|j: int|
                            0 <= j < reserve.len implies !self.nodes@.contains_key(
                            #[trigger] reserve.held()[j],
                        ) by {
                            assert(held[j] != held[held.len() - 1]);
                        }
                        assert forall|v: u64| #[trigger] self@(v) == old(self)@(v) by {
                            if pre.uses(v, table, i as int) {
                                proofs::lemma_index(v, (l - 1) as nat);
                                assert(spec::absent::<F>(
                                    self.contents()[child][table_index(v, (l - 1) as nat) as int],
                                    (l - 1) as nat,
                                ));
                            }
                            assert(pre@(v) == old(self)@(v));
                        }
                        pre.lemma_visits_frame(
                            self.contents(),
                            self.root,
                            self.levels as nat,
                            va,
                            table,
                        );
                        self.lemma_visits_next(self.root, self.levels as nat, va, table, child);
                        assert(!old(self).nodes@.contains_key(child));
                        assert forall|x: u64, j: int|
                            old(self).nodes@.contains_key(x) && 0 <= j < 512 && F::interp(
                                #[trigger] old(self).contents()[x][j],
                                old(self).nodes@[x].level,
                            ) is Table implies self.contents().contains_key(x)
                            && self.contents()[x][j] == old(self).contents()[x][j] by {
                            assert(pre.contents()[x][j] == old(self).contents()[x][j]);
                            assert(pre.nodes@[x] == old(self).nodes@[x]);
                        }
                        if old(self).pruned() {
                            pre.lemma_pruned_last(va, table);
                            assert forall|x: u64| #[trigger]
                                self.nodes@.contains_key(x) && x != self.root && self.empty(
                                    x,
                                ) implies spec::visits::<F>(
                                self.contents(),
                                self.root,
                                self.levels as nat,
                                va,
                                x,
                            ) by {
                                if x == table {
                                    assert(F::interp(
                                        self.contents()[table][i as int],
                                        l as nat,
                                    ) is Table);
                                } else if x != child {
                                    assert(self.contents()[x] == pre.contents()[x]);
                                }
                            }
                        }
                        // Until the link, the memories hold `child` besides, which nothing links.

                        assert(allocated.remove(child) =~= pre.contents());
                        assert(pre.contents().submap_of(allocated));
                        pre.lemma_walk_supermap(allocated);
                        assert forall|k: int|
                            0 <= k <= pre.history().len() implies #[trigger] self.history()[k]
                            == adopted[k] by {
                            assert(cleared.subrange(0, adopted.len() as int)[k] == cleared[k]);
                        }
                        assert forall|k: int|
                            0 <= k < old(self).history().len() implies #[trigger] self.history()[k]
                            == old(self).history()[k] by {
                            assert(self.history()[k] == pre.history()[k]);
                        }
                        assert forall|k: int, v: u64|
                            old(self).history().len() <= k
                                < self.history().len() implies #[trigger] spec::walk::<F>(
                            self.history()[k],
                            self.root,
                            self.levels as nat,
                            v,
                        ) == old(self)@(v) by {
                            assert(pre@(v) == old(self)@(v));
                            if k < pre.history().len() {
                                assert(self.history()[k] == pre.history()[k]);
                            } else if k == pre.history().len() {
                                assert(self.history()[k] == allocated);
                            } else if k < cleared.len() {
                                assert(self.history()[k] == cleared[k]);
                                pre.lemma_walk_supermap(cleared[k]);
                            } else {
                                assert(self.history()[k] == self.contents());
                                assert(self@(v) == old(self)@(v));
                            }
                        }
                        // Until the link, each change adds or clears `child`, which nothing
                        // links; the link keeps the tables.
                        if old(self).synced() {
                            let h = self.history();
                            let n = pre.history().len();
                            assert forall|j: int|
                                n - 1 <= j < h.len() - 1 implies pre.contents().submap_of(
                                #[trigger] h[j],
                            ) by {
                                if j < n {
                                    assert(h[j] == pre.history()[j]);
                                } else if j == n {
                                    assert(h[j] == allocated);
                                } else {
                                    assert(h[j] == cleared[j]);
                                }
                            }
                            assert forall|x: u64, j: int|
                                pre.nodes@.contains_key(x) && 0 <= j < 512 && F::interp(
                                    #[trigger] pre.contents()[x][j],
                                    pre.nodes@[x].level,
                                ) is Table implies self.contents().contains_key(x)
                                && self.contents()[x][j] == pre.contents()[x][j] by {
                                if x == table && j == i as int {
                                    assert(pre.nodes@[x].level == l as nat);
                                }
                            }
                            assert forall|k: int|
                                n - 1 <= k < h.len() - 1 implies #[trigger] spec::step_ok::<F>(
                                h,
                                k,
                                pre.spec_root(),
                                pre.spec_levels() as nat,
                                pre.spec_max_leaf() as nat,
                                pre.spec_max_phys(),
                            ) by {
                                if k < h.len() - 2 {
                                    pre.lemma_step_supermap(h, k);
                                } else {
                                    pre.lemma_step_core(*self, h, k);
                                }
                            }
                            proofs::lemma_disciplined_extend::<F>(
                                pre.history(),
                                old(self).history().len() - 1,
                                h,
                                pre.spec_root(),
                                pre.spec_levels() as nat,
                                pre.spec_max_leaf() as nat,
                                pre.spec_max_phys(),
                            );
                            // Adopting `child` adds it, and clearing it and linking it keep
                            // the frames.
                            assert forall|j: int|
                                n - 1 <= j < h.len() - 1 implies #[trigger] h[j].dom() <= h[j
                                + 1].dom() by {
                                if j == n - 1 {
                                    assert(h[j] == pre.contents());
                                    assert(h[j + 1] == allocated);
                                } else if j < cleared.len() - 1 {
                                    assert(h[j] == cleared[j] && h[j + 1] == cleared[j + 1]);
                                } else {
                                    assert(h[j] == cleared[j] && h[j + 1] == self.contents());
                                }
                            }
                            proofs::lemma_growing_concat(
                                pre.history(),
                                old(self).history().len() - 1,
                                h,
                            );
                        }
                    }
                    table = child;
                },
            }
            l -= 1;
        }
        proof {
            reserve.held().to_set_ensures();
            assert(reserve.held().to_set() =~= Set::<u64>::empty());
            assert(alloc.used().difference(self.frames()) =~= old(alloc).used().difference(
                old(self).frames(),
            ));
            if taken {
                proofs::lemma_index(va, level as nat);
                assert(spec::absent::<F>(
                    self.contents()[table][table_index(va, level as nat) as int],
                    level as nat,
                ));
            }
        }
        Ok(table)
    }

    /// Maps the page at `addr`, of the size that entries at `level` map, with `attrs`, where it
    /// contains `va`, and adds the tables that it needs on the way, with frames from `alloc`. If a
    /// page or a table is already there, it fails with `Occupied`, and if it can't allocate the
    /// tables, with `OutOfMemory`. It takes every frame that it needs before it changes any
    /// table, so a map that fails changes nothing: no processor can have walked a table that it
    /// would give back. Until the write that maps the page, every memory that it goes through
    /// translates each address as before.
    pub fn map<A: FrameAlloc>(
        &mut self,
        alloc: &mut A,
        va: u64,
        level: u64,
        addr: u64,
        attrs: F::Attrs,
    ) -> (r: Result<(), Error>)
        requires
            old(self).wf(),
            old(alloc).inv(),
            old(self).frames() <= old(alloc).used(),
            1 <= level <= old(self).spec_max_leaf(),
            encodable::<F>(Entry::Page { addr, attrs }, level as nat),
            addr + page_size(level as nat) <= old(self).spec_max_phys(),
        ensures
            final(self).wf(),
            final(self).same_shape(old(self)),
            final(alloc).inv(),
            old(self).frames() <= final(self).frames(),
            final(self).frames() <= final(alloc).used(),
            final(alloc).used().difference(final(self).frames()) == old(alloc).used().difference(
                old(self).frames(),
            ),
            r is Ok ==> forall|v: u64| #[trigger]
                final(self)@(v) == if spec::same_page(
                    v,
                    va,
                    level as nat,
                    old(self).spec_levels() as nat,
                ) {
                    Some(Leaf { addr, level, attrs })
                } else {
                    old(self)@(v)
                },
            r is Ok ==> forall|v: u64|
                spec::same_page(v, va, level as nat, old(self).spec_levels() as nat)
                    ==> #[trigger] old(self)@(v) is None,
            r is Ok ==> spec::walk_steps::<F>(
                old(self).history(),
                final(self).history(),
                old(self).spec_root(),
                old(self).spec_levels() as nat,
                old(self)@,
                final(self).contents(),
            ),
            r is Err ==> forall|v: u64| #[trigger] final(self)@(v) == old(self)@(v),
            r is Err ==> *final(self) == *old(self) && final(alloc).used() == old(alloc).used(),
            r == Err::<(), Error>(Error::Occupied) ==> level > 1 || old(self)@(va) is Some,
            old(self).pruned() ==> final(self).pruned_but(va),
            old(self).pruned() && r is Ok ==> final(self).pruned(),
            forall|v: u64, l: nat| #[trigger]
                old(self).slot(v, l) && !(level <= l && spec::same_page(
                    v,
                    va,
                    l,
                    old(self).spec_levels() as nat,
                )) ==> final(self).slot(v, l),
            forall|v: u64| #[trigger]
                spec::keeps_tables::<F>(
                    old(self).contents(),
                    final(self).contents(),
                    old(self).spec_root(),
                    old(self).spec_levels() as nat,
                    v,
                ),
            old(self).synced() ==> spec::disciplined::<F>(
                final(self).history(),
                old(self).history().len() - 1,
                old(self).spec_root(),
                old(self).spec_levels() as nat,
                old(self).spec_max_leaf() as nat,
                old(self).spec_max_phys(),
            ),
            old(self).synced() ==> spec::growing(
                final(self).history(),
                old(self).history().len() - 1,
            ),
    {
        proof {
            self.lemma_keeps(self.contents());
        }
        let table = self.reach(alloc, va, level)?;
        let i = index(va, level);
        let entry = self.mem.read(table, i);
        proof {
            self.lemma_entry(table, i as int);
            self.lemma_walk_visits(self.root, self.levels as nat, va, table);
        }
        match F::decode(entry, level) {
            Entry::Absent => {
                let ghost pre = *self;
                let page = F::encode(Entry::Page { addr, attrs }, level);
                self.mem.write(table, i, page);
                proof {
                    pre.lemma_write_leaf(*self, table, i as int, page);
                    pre.lemma_write_slots(*self, table, i as int, page);
                    assert forall|v: u64, k: nat| #[trigger]
                        old(self).slot(v, k) && !(level <= k && spec::same_page(
                            v,
                            va,
                            k,
                            self.levels as nat,
                        )) implies self.slot(v, k) by {
                        pre.lemma_uses(va, table, v);
                    }
                    assert forall|v: u64| #[trigger]
                        self@(v) == if spec::same_page(v, va, level as nat, self.levels as nat) {
                            Some(Leaf { addr, level, attrs })
                        } else {
                            old(self)@(v)
                        } by {
                        pre.lemma_uses(va, table, v);
                        assert(pre@(v) == old(self)@(v));
                    }
                    assert forall|v: u64|
                        spec::same_page(
                            v,
                            va,
                            level as nat,
                            self.levels as nat,
                        ) implies #[trigger] old(self)@(v) is None by {
                        pre.lemma_uses(va, table, v);
                        assert(pre@(v) == old(self)@(v));
                    }
                    if old(self).pruned() {
                        pre.lemma_pruned_last(va, table);
                        assert forall|x: u64| #[trigger]
                            self.nodes@.contains_key(x) && x != self.root implies !self.empty(
                            x,
                        ) by {
                            if x == table {
                                assert(F::interp(
                                    self.contents()[table][i as int],
                                    level as nat,
                                ) is Page);
                            } else {
                                assert(self.contents()[x] == pre.contents()[x]);
                            }
                        }
                    }
                    assert forall|x: u64, j: int|
                        old(self).nodes@.contains_key(x) && 0 <= j < 512 && F::interp(
                            #[trigger] old(self).contents()[x][j],
                            old(self).nodes@[x].level,
                        ) is Table implies self.contents().contains_key(x) && self.contents()[x][j]
                        == old(self).contents()[x][j] by {
                        assert(pre.contents()[x][j] == old(self).contents()[x][j]);
                        assert(pre.nodes@[x] == old(self).nodes@[x]);
                    }
                    old(self).lemma_keeps(self.contents());
                    assert(self.history().subrange(0, old(self).history().len() as int) =~= old(
                        self,
                    ).history());
                    assert forall|k: int, v: u64|
                        old(self).history().len() <= k < self.history().len()
                            - 1 implies #[trigger] spec::walk::<F>(
                        self.history()[k],
                        old(self).spec_root(),
                        old(self).spec_levels() as nat,
                        v,
                    ) == old(self)@(v) by {
                        assert(self.history()[k] == pre.history()[k]);
                    }
                    if old(self).synced() {
                        assert(pre.keeps_links(self.contents()));
                        pre.lemma_disciplined_write(*self);
                        proofs::lemma_disciplined_concat::<F>(
                            pre.history(),
                            old(self).history().len() - 1,
                            self.history(),
                            pre.spec_root(),
                            pre.spec_levels() as nat,
                            pre.spec_max_leaf() as nat,
                            pre.spec_max_phys(),
                        );
                        assert(self.contents().dom() =~= pre.contents().dom());
                        assert(spec::growing(self.history(), pre.history().len() - 1));
                        proofs::lemma_growing_concat(
                            pre.history(),
                            old(self).history().len() - 1,
                            self.history(),
                        );
                    }
                }
                Ok(())
            },
            _ => {
                proof {
                    if F::interp(entry, level as nat) is Page {
                        assert(self@(va) is Some);
                    }
                }
                Err(Error::Occupied)
            },
        }
    }

    /// Maps the page at `addr`, of the size that entries at `level` map, with `attrs`, where it
    /// contains `va`, as a table of the 512 pages one level down that cover it, and adds the
    /// tables that it needs on the way, that one included, with frames from `alloc`. The table is
    /// full before one write links it, so a walk finds either none of its pages or all of them:
    /// until that write, every memory that it goes through translates each address as before.
    /// If a page or a table is already there, it fails with `Occupied`, and if it can't allocate
    /// the tables, with `OutOfMemory`; like `map`, it then changes nothing.
    pub fn map_table<A: FrameAlloc>(
        &mut self,
        alloc: &mut A,
        va: u64,
        level: u64,
        addr: u64,
        attrs: F::Attrs,
    ) -> (r: Result<(), Error>)
        requires
            old(self).wf(),
            old(alloc).inv(),
            old(self).frames() <= old(alloc).used(),
            2 <= level <= 3,
            level <= old(self).spec_levels(),
            level - 1 <= old(self).spec_max_leaf(),
            addr as nat % page_size(level as nat) == 0,
            encodable::<F>(Entry::Page { addr, attrs }, (level - 1) as nat),
            addr + page_size(level as nat) <= old(self).spec_max_phys(),
        ensures
            final(self).wf(),
            final(self).same_shape(old(self)),
            final(alloc).inv(),
            old(self).frames() <= final(self).frames(),
            final(self).frames() <= final(alloc).used(),
            final(alloc).used().difference(final(self).frames()) == old(alloc).used().difference(
                old(self).frames(),
            ),
            r is Ok ==> forall|v: u64| #[trigger]
                final(self)@(v) == if spec::same_page(
                    v,
                    va,
                    level as nat,
                    old(self).spec_levels() as nat,
                ) {
                    Some(
                        Leaf {
                            addr: (addr + table_index(v, (level - 1) as nat) * page_size(
                                (level - 1) as nat,
                            )) as u64,
                            level: (level - 1) as u64,
                            attrs,
                        },
                    )
                } else {
                    old(self)@(v)
                },
            r is Ok ==> forall|v: u64|
                spec::same_page(v, va, level as nat, old(self).spec_levels() as nat)
                    ==> #[trigger] old(self)@(v) is None,
            r is Ok ==> spec::walk_steps::<F>(
                old(self).history(),
                final(self).history(),
                old(self).spec_root(),
                old(self).spec_levels() as nat,
                old(self)@,
                final(self).contents(),
            ),
            r is Err ==> forall|v: u64| #[trigger] final(self)@(v) == old(self)@(v),
            r is Err ==> *final(self) == *old(self) && final(alloc).used() == old(alloc).used(),
            old(self).pruned() ==> final(self).pruned_but(va),
            old(self).pruned() && r is Ok ==> final(self).pruned(),
            forall|v: u64| #[trigger]
                spec::keeps_tables::<F>(
                    old(self).contents(),
                    final(self).contents(),
                    old(self).spec_root(),
                    old(self).spec_levels() as nat,
                    v,
                ),
            old(self).synced() ==> spec::disciplined::<F>(
                final(self).history(),
                old(self).history().len() - 1,
                old(self).spec_root(),
                old(self).spec_levels() as nat,
                old(self).spec_max_leaf() as nat,
                old(self).spec_max_phys(),
            ),
            old(self).synced() ==> spec::growing(
                final(self).history(),
                old(self).history().len() - 1,
            ),
    {
        proof {
            self.lemma_keeps(self.contents());
            if self.synced() {
                self.lemma_disciplined_start();
            }
        }
        let child = match alloc.alloc() {
            Some(f) => f,
            None => return Err(Error::OutOfMemory),
        };
        if child >= self.max_phys {
            alloc.release(child);
            proof {
                assert(alloc.used() =~= old(alloc).used());
            }
            return Err(Error::OutOfMemory);
        }
        let ghost taken = alloc.used();
        let table = match self.reach(alloc, va, level) {
            Ok(t) => t,
            Err(e) => {
                alloc.release(child);
                proof {
                    assert(alloc.used() =~= old(alloc).used());
                }
                return Err(e);
            },
        };
        let i = index(va, level);
        let entry = self.mem.read(table, i);
        proof {
            self.lemma_entry(table, i as int);
            assert(taken.difference(old(self).frames()).contains(child));
        }
        match F::decode(entry, level) {
            Entry::Absent => {
                let ghost pre = *self;
                self.mem.adopt(child);
                let ghost allocated = self.mem.contents();
                let ghost adopted = self.mem.history();
                fill::<F, M>(&mut self.mem, child, level - 1, addr, attrs);
                let ghost filled = self.mem.history();
                let link = F::encode(Entry::Table { addr: child }, level);
                self.mem.write(table, i, link);
                self.nodes = Ghost(
                    self.nodes@.insert(
                        child,
                        Node { level: (level - 1) as nat, parent: table, index: i as nat },
                    ),
                );
                proof {
                    assert forall|x: u64| #[trigger]
                        pre.nodes@.contains_key(x) && x != table implies self.contents()[x]
                        == pre.contents()[x] by {
                        assert(pre.node_ok(x));
                        assert(allocated.contains_key(x));
                    }
                    assert(pre.node_ok(table));
                    assert(allocated.contains_key(table));
                    assert(self.contents().dom() =~= pre.contents().dom().insert(child));
                    assert forall|j: int| 0 <= j < 512 implies pre.leaf_ok(
                        #[trigger] self.contents()[child][j],
                        (level - 1) as nat,
                    ) by {
                        proofs::lemma_sub_page(addr as nat, level as nat, j);
                    }
                    pre.lemma_write_link(*self, table, i as int, link, child);
                    assert(self.frames() =~= pre.frames().insert(child));
                    assert forall|x: u64| #[trigger]
                        alloc.used().difference(self.frames()).contains(x) == old(
                            alloc,
                        ).used().difference(old(self).frames()).contains(x) by {
                        assert(alloc.used().difference(pre.frames()).contains(x)
                            == taken.difference(old(self).frames()).contains(x));
                    }
                    assert(alloc.used().difference(self.frames()) =~= old(alloc).used().difference(
                        old(self).frames(),
                    ));
                    assert forall|v: u64| #[trigger]
                        self@(v) == if spec::same_page(v, va, level as nat, self.levels as nat) {
                            Some(
                                Leaf {
                                    addr: (addr + table_index(v, (level - 1) as nat) * page_size(
                                        (level - 1) as nat,
                                    )) as u64,
                                    level: (level - 1) as u64,
                                    attrs,
                                },
                            )
                        } else {
                            old(self)@(v)
                        } by {
                        pre.lemma_uses(va, table, v);
                        proofs::lemma_index(v, (level - 1) as nat);
                        assert(pre@(v) == old(self)@(v));
                    }
                    assert forall|v: u64|
                        spec::same_page(
                            v,
                            va,
                            level as nat,
                            self.levels as nat,
                        ) implies #[trigger] old(self)@(v) is None by {
                        pre.lemma_uses(va, table, v);
                        assert(pre@(v) == old(self)@(v));
                    }
                    if old(self).pruned() {
                        pre.lemma_pruned_last(va, table);
                        assert forall|x: u64| #[trigger]
                            self.nodes@.contains_key(x) && x != self.root implies !self.empty(
                            x,
                        ) by {
                            if x == table {
                                assert(F::interp(
                                    self.contents()[table][i as int],
                                    level as nat,
                                ) is Table);
                            } else if x == child {
                                assert(F::interp(
                                    self.contents()[child][0],
                                    (level - 1) as nat,
                                ) is Page);
                            } else {
                                assert(self.contents()[x] == pre.contents()[x]);
                            }
                        }
                    }
                    assert forall|x: u64, j: int|
                        old(self).nodes@.contains_key(x) && 0 <= j < 512 && F::interp(
                            #[trigger] old(self).contents()[x][j],
                            old(self).nodes@[x].level,
                        ) is Table implies self.contents().contains_key(x) && self.contents()[x][j]
                        == old(self).contents()[x][j] by {
                        assert(pre.contents()[x][j] == old(self).contents()[x][j]);
                        assert(pre.nodes@[x] == old(self).nodes@[x]);
                    }
                    old(self).lemma_keeps(self.contents());
                    // Until the link, the memories hold `child` besides, which nothing links.
                    assert(allocated.remove(child) =~= pre.contents());
                    assert(pre.contents().submap_of(allocated));
                    pre.lemma_walk_supermap(allocated);
                    assert forall|k: int|
                        0 <= k <= pre.history().len() implies #[trigger] self.history()[k]
                        == adopted[k] by {
                        assert(filled.subrange(0, adopted.len() as int)[k] == filled[k]);
                    }
                    assert(self.history().subrange(0, old(self).history().len() as int) =~= old(
                        self,
                    ).history());
                    assert forall|k: int, v: u64|
                        old(self).history().len() <= k < self.history().len()
                            - 1 implies #[trigger] spec::walk::<F>(
                        self.history()[k],
                        old(self).spec_root(),
                        old(self).spec_levels() as nat,
                        v,
                    ) == old(self)@(v) by {
                        assert(pre@(v) == old(self)@(v));
                        if k < pre.history().len() {
                            assert(self.history()[k] == pre.history()[k]);
                        } else if k == pre.history().len() {
                            assert(self.history()[k] == allocated);
                        } else {
                            assert(self.history()[k] == filled[k]);
                            pre.lemma_walk_supermap(filled[k]);
                        }
                    }
                    // Until the link, each change adds or fills `child`, which nothing links;
                    // the link keeps the tables.
                    if old(self).synced() {
                        let h = self.history();
                        let n = pre.history().len();
                        assert forall|j: int|
                            n - 1 <= j < h.len() - 1 implies pre.contents().submap_of(
                            #[trigger] h[j],
                        ) by {
                            if j < n {
                                assert(h[j] == pre.history()[j]);
                            } else if j == n {
                                assert(h[j] == allocated);
                            } else {
                                assert(h[j] == filled[j]);
                            }
                        }
                        assert forall|x: u64, j: int|
                            pre.nodes@.contains_key(x) && 0 <= j < 512 && F::interp(
                                #[trigger] pre.contents()[x][j],
                                pre.nodes@[x].level,
                            ) is Table implies self.contents().contains_key(x)
                            && self.contents()[x][j] == pre.contents()[x][j] by {
                            if x == table && j == i as int {
                                assert(pre.nodes@[x].level == level as nat);
                            }
                        }
                        assert forall|k: int|
                            n - 1 <= k < h.len() - 1 implies #[trigger] spec::step_ok::<F>(
                            h,
                            k,
                            pre.spec_root(),
                            pre.spec_levels() as nat,
                            pre.spec_max_leaf() as nat,
                            pre.spec_max_phys(),
                        ) by {
                            if k < h.len() - 2 {
                                pre.lemma_step_supermap(h, k);
                            } else {
                                pre.lemma_step_core(*self, h, k);
                            }
                        }
                        proofs::lemma_disciplined_extend::<F>(
                            pre.history(),
                            old(self).history().len() - 1,
                            h,
                            pre.spec_root(),
                            pre.spec_levels() as nat,
                            pre.spec_max_leaf() as nat,
                            pre.spec_max_phys(),
                        );
                        // Adopting `child` adds it, and filling it and linking it keep the frames.
                        assert forall|j: int| n - 1 <= j < h.len() - 1 implies #[trigger] h[j].dom()
                            <= h[j + 1].dom() by {
                            if j == n - 1 {
                                assert(h[j] == pre.contents());
                                assert(h[j + 1] == allocated);
                            } else if j < filled.len() - 1 {
                                assert(h[j] == filled[j] && h[j + 1] == filled[j + 1]);
                            } else {
                                assert(h[j] == filled[j] && h[j + 1] == self.contents());
                            }
                        }
                        proofs::lemma_growing_concat(
                            pre.history(),
                            old(self).history().len() - 1,
                            h,
                        );
                    }
                }
                Ok(())
            },
            _ => {
                alloc.release(child);
                proof {
                    assert(alloc.used() =~= old(alloc).used());
                }
                Err(Error::Occupied)
            },
        }
    }

    /// Maps the page at `addr` at `level`, with `attrs`, into the slot of `va` at `level`, which
    /// the tables already reach, so that it needs no new table and can't fail: this is how a
    /// page that `unmap` removed comes back.
    pub fn remap(&mut self, va: u64, level: u64, addr: u64, attrs: F::Attrs)
        requires
            old(self).wf(),
            old(self).slot(va, level as nat),
            1 <= level <= old(self).spec_max_leaf(),
            encodable::<F>(Entry::Page { addr, attrs }, level as nat),
            addr + page_size(level as nat) <= old(self).spec_max_phys(),
        ensures
            final(self).wf(),
            final(self).same_shape(old(self)),
            final(self).frames() == old(self).frames(),
            forall|v: u64| #[trigger]
                final(self)@(v) == if spec::same_page(
                    v,
                    va,
                    level as nat,
                    old(self).spec_levels() as nat,
                ) {
                    Some(Leaf { addr, level, attrs })
                } else {
                    old(self)@(v)
                },
            forall|v: u64, l: nat| #[trigger]
                old(self).slot(v, l) && !(l == level && spec::same_page(
                    v,
                    va,
                    l,
                    old(self).spec_levels() as nat,
                )) ==> final(self).slot(v, l),
            forall|v: u64| #[trigger]
                spec::keeps_tables::<F>(
                    old(self).contents(),
                    final(self).contents(),
                    old(self).spec_root(),
                    old(self).spec_levels() as nat,
                    v,
                ),
            final(self).history() == old(self).history().push(final(self).contents()),
            old(self).synced() ==> spec::disciplined::<F>(
                final(self).history(),
                old(self).history().len() - 1,
                old(self).spec_root(),
                old(self).spec_levels() as nat,
                old(self).spec_max_leaf() as nat,
                old(self).spec_max_phys(),
            ),
            old(self).synced() ==> spec::growing(
                final(self).history(),
                old(self).history().len() - 1,
            ),
    {
        let ghost s = choose|s: u64| self.slot_at(va, level as nat, s);
        let mut table = self.root;
        let mut l = self.levels;
        while l > level
            invariant
                self.wf(),
                *self == *old(self),
                1 <= level <= l <= self.levels,
                self.slot_at(va, level as nat, s),
                self.has_node(table, l as nat),
                spec::visits::<F>(self.contents(), self.root, self.levels as nat, va, table),
                spec::visits::<F>(self.contents(), table, l as nat, va, s),
            decreases l,
        {
            let i = index(va, l);
            let entry = self.mem.read(table, i);
            proof {
                self.lemma_entry(table, i as int);
                assert(table != s);
                assert(F::interp(entry, l as nat) is Table);
            }
            if let Entry::Table { addr: next } = F::decode(entry, l) {
                proof {
                    self.lemma_visits_next(self.root, self.levels as nat, va, table, next);
                }
                table = next;
            }
            l -= 1;
        }
        let i = index(va, level);
        proof {
            self.lemma_visits_level(table, level as nat, va, s);
            self.lemma_entry(table, i as int);
        }
        let ghost pre = *self;
        let page = F::encode(Entry::Page { addr, attrs }, level);
        self.mem.write(table, i, page);
        proof {
            assert(self.contents().dom() =~= pre.contents().dom());
            pre.lemma_write_leaf(*self, table, i as int, page);
            pre.lemma_write_slots(*self, table, i as int, page);
            assert forall|v: u64, k: nat| #[trigger]
                old(self).slot(v, k) && !(k == level && spec::same_page(
                    v,
                    va,
                    k,
                    self.levels as nat,
                )) implies self.slot(v, k) by {
                pre.lemma_uses(va, table, v);
            }
            assert forall|v: u64| #[trigger]
                self@(v) == if spec::same_page(v, va, level as nat, self.levels as nat) {
                    Some(Leaf { addr, level, attrs })
                } else {
                    old(self)@(v)
                } by {
                pre.lemma_uses(va, table, v);
            }
            assert(pre.keeps_links(self.contents()));
            pre.lemma_keeps(self.contents());
            if pre.synced() {
                pre.lemma_disciplined_write(*self);
            }
        }
    }

    /// The table at `level` whose entry maps `va`, when an entry at `level` maps it.
    fn table_of(&self, va: u64, level: u64) -> (table: u64)
        requires
            self.wf(),
            self@(va) matches Some(leaf) && leaf.level == level,
        ensures
            self.has_node(table, level as nat),
            spec::visits::<F>(self.contents(), self.root, self.levels as nat, va, table),
            F::interp(self.contents()[table][table_index(va, level as nat) as int], level as nat)
                == (Entry::Page { addr: self@(va)->0.addr, attrs: self@(va)->0.attrs }),
    {
        proof {
            proofs::lemma_walk_level::<F>(self.contents(), self.root, self.levels as nat, va);
        }
        let mut table = self.root;
        let mut l = self.levels;
        while l > level
            invariant
                self.wf(),
                self@(va) matches Some(leaf) && leaf.level == level,
                1 <= level <= l <= self.levels,
                self.has_node(table, l as nat),
                spec::visits::<F>(self.contents(), self.root, self.levels as nat, va, table),
                spec::walk::<F>(self.contents(), table, l as nat, va) == self@(va),
            decreases l,
        {
            let i = index(va, l);
            let entry = self.mem.read(table, i);
            proof {
                self.lemma_entry(table, i as int);
            }
            if let Entry::Table { addr } = F::decode(entry, l) {
                proof {
                    self.lemma_visits_next(self.root, self.levels as nat, va, table, addr);
                }
                table = addr;
            }
            l -= 1;
        }
        proof {
            let i = table_index(va, level as nat) as int;
            proofs::lemma_index(va, level as nat);
            self.lemma_entry(table, i);
            if let Entry::Table { addr } = F::interp(self.contents()[table][i], level as nat) {
                proofs::lemma_walk_level::<F>(self.contents(), addr, (level - 1) as nat, va);
            }
        }
        table
    }

    /// Unmaps the page that maps `va`, which an entry at `level` maps. The absent entry is the slot
    /// of `va` at `level`, and of every address in its page (`lemma_same_page_slot`).
    pub fn unmap(&mut self, va: u64, level: u64)
        requires
            old(self).wf(),
            old(self)@(va) matches Some(leaf) && leaf.level == level,
        ensures
            final(self).wf(),
            final(self).same_shape(old(self)),
            final(self).frames() == old(self).frames(),
            forall|v: u64| #[trigger]
                final(self)@(v) == if spec::same_page(
                    v,
                    va,
                    level as nat,
                    old(self).spec_levels() as nat,
                ) {
                    None
                } else {
                    old(self)@(v)
                },
            final(self).slot(va, level as nat),
            forall|v: u64, l: nat| #[trigger] old(self).slot(v, l) ==> final(self).slot(v, l),
            old(self).pruned() ==> final(self).pruned_but(va),
            forall|w: u64|
                old(self).pruned_but(w) && spec::same_page(
                    w,
                    va,
                    level as nat + 1,
                    old(self).spec_levels() as nat,
                ) ==> #[trigger] final(self).pruned_but(w),
            forall|v: u64| #[trigger]
                spec::keeps_tables::<F>(
                    old(self).contents(),
                    final(self).contents(),
                    old(self).spec_root(),
                    old(self).spec_levels() as nat,
                    v,
                ),
            final(self).history() == old(self).history().push(final(self).contents()),
            old(self).synced() ==> spec::disciplined::<F>(
                final(self).history(),
                old(self).history().len() - 1,
                old(self).spec_root(),
                old(self).spec_levels() as nat,
                old(self).spec_max_leaf() as nat,
                old(self).spec_max_phys(),
            ),
            old(self).synced() ==> spec::shrinking(
                final(self).history(),
                old(self).history().len() - 1,
            ),
            old(self).synced() ==> spec::growing(
                final(self).history(),
                old(self).history().len() - 1,
            ),
    {
        let table = self.table_of(va, level);
        let i = index(va, level);
        let ghost pre = *self;
        let absent = F::encode(Entry::Absent, level);
        self.mem.write(table, i, absent);
        proof {
            assert(self.contents().dom() =~= pre.contents().dom());
            pre.lemma_entry(table, i as int);
            pre.lemma_write_leaf(*self, table, i as int, absent);
            pre.lemma_write_slots(*self, table, i as int, absent);
            assert forall|v: u64| #[trigger]
                self@(v) == if spec::same_page(v, va, level as nat, self.levels as nat) {
                    None
                } else {
                    old(self)@(v)
                } by {
                pre.lemma_uses(va, table, v);
            }
            if old(self).pruned() {
                pre.lemma_visits_frame(self.contents(), self.root, self.levels as nat, va, table);
                assert forall|x: u64| #[trigger]
                    self.nodes@.contains_key(x) && x != self.root && self.empty(
                        x,
                    ) implies spec::visits::<F>(
                    self.contents(),
                    self.root,
                    self.levels as nat,
                    va,
                    x,
                ) by {
                    if x != table {
                        assert(self.contents()[x] == pre.contents()[x]);
                    }
                }
            }
            assert forall|w: u64|
                old(self).pruned_but(w) && spec::same_page(
                    w,
                    va,
                    level as nat + 1,
                    self.levels as nat,
                ) implies #[trigger] self.pruned_but(w) by {
                pre.lemma_same_page_visits(pre.root, pre.levels as nat, va, w, table);
                pre.lemma_write_pruned_but(*self, table, i as int, w);
            }
            assert(pre.keeps_links(self.contents()));
            pre.lemma_keeps(self.contents());
            if pre.synced() {
                pre.lemma_disciplined_write(*self);
            }
        }
    }

    /// Gives the page that maps `va`, which an entry at `level` maps, the attributes `attrs`.
    pub fn protect(&mut self, va: u64, level: u64, attrs: F::Attrs)
        requires
            old(self).wf(),
            old(self)@(va) matches Some(leaf) && leaf.level == level,
            F::attrs_wf(attrs),
        ensures
            final(self).wf(),
            final(self).same_shape(old(self)),
            final(self).frames() == old(self).frames(),
            forall|v: u64| #[trigger]
                final(self)@(v) == if spec::same_page(
                    v,
                    va,
                    level as nat,
                    old(self).spec_levels() as nat,
                ) {
                    Some(Leaf { addr: old(self)@(va)->0.addr, level, attrs })
                } else {
                    old(self)@(v)
                },
            forall|v: u64, l: nat| #[trigger] old(self).slot(v, l) ==> final(self).slot(v, l),
            old(self).pruned() ==> final(self).pruned(),
            forall|v: u64| #[trigger]
                spec::keeps_tables::<F>(
                    old(self).contents(),
                    final(self).contents(),
                    old(self).spec_root(),
                    old(self).spec_levels() as nat,
                    v,
                ),
            final(self).history() == old(self).history().push(final(self).contents()),
            old(self).synced() ==> spec::disciplined::<F>(
                final(self).history(),
                old(self).history().len() - 1,
                old(self).spec_root(),
                old(self).spec_levels() as nat,
                old(self).spec_max_leaf() as nat,
                old(self).spec_max_phys(),
            ),
            old(self).synced() ==> spec::shrinking(
                final(self).history(),
                old(self).history().len() - 1,
            ),
            old(self).synced() ==> spec::growing(
                final(self).history(),
                old(self).history().len() - 1,
            ),
    {
        proof {
            self.lemma_keeps(self.contents());
        }
        let table = self.table_of(va, level);
        let i = index(va, level);
        // The entry maps the page that maps `va`, by `table_of`.
        if let Entry::Page { addr, .. } = F::decode(self.mem.read(table, i), level) {
            let ghost pre = *self;
            proof {
                pre.lemma_entry(table, i as int);
            }
            let page = F::encode(Entry::Page { addr, attrs }, level);
            self.mem.write(table, i, page);
            proof {
                assert(self.contents().dom() =~= pre.contents().dom());
                pre.lemma_write_leaf(*self, table, i as int, page);
                pre.lemma_write_slots(*self, table, i as int, page);
                assert forall|v: u64| #[trigger]
                    self@(v) == if spec::same_page(v, va, level as nat, self.levels as nat) {
                        Some(Leaf { addr, level, attrs })
                    } else {
                        old(self)@(v)
                    } by {
                    pre.lemma_uses(va, table, v);
                }
                assert forall|x: u64| #[trigger]
                    self.nodes@.contains_key(x) && x != self.root && old(
                        self,
                    ).pruned() implies !self.empty(x) by {
                    if x == table {
                        assert(F::interp(self.contents()[table][i as int], level as nat) is Page);
                    } else {
                        assert(self.contents()[x] == pre.contents()[x]);
                    }
                }
                assert(pre.keeps_links(self.contents()));
                pre.lemma_keeps(self.contents());
                if pre.synced() {
                    pre.lemma_disciplined_write(*self);
                }
            }
        }
    }

    /// Replaces the page that maps `va`, which an entry at `level` above 1 maps, by a table of the
    /// 512 pages one level down that cover it, with its attributes: every address keeps its
    /// translation. The table's frame comes from `alloc`; if it has none, it fails with
    /// `OutOfMemory`, and the view is unchanged.
    // Its own prover: in the crate's shared one, the body check ran past the crate's rlimit under
    // one of the stability workflow's random seeds (smt.random_seed=1).
    #[verifier::spinoff_prover]
    pub fn split<A: FrameAlloc>(&mut self, alloc: &mut A, va: u64, level: u64) -> (r: Result<
        (),
        Error,
    >)
        requires
            old(self).wf(),
            old(alloc).inv(),
            old(self).frames() <= old(alloc).used(),
            old(self)@(va) matches Some(leaf) && leaf.level == level,
            2 <= level,
        ensures
            final(self).wf(),
            final(self).same_shape(old(self)),
            final(alloc).inv(),
            final(self).frames() <= final(alloc).used(),
            final(alloc).used().difference(final(self).frames()) == old(alloc).used().difference(
                old(self).frames(),
            ),
            r is Ok ==> forall|v: u64| #[trigger]
                final(self)@(v) == if spec::same_page(
                    v,
                    va,
                    level as nat,
                    old(self).spec_levels() as nat,
                ) {
                    Some(
                        Leaf {
                            addr: (old(self)@(va)->0.addr + table_index(v, (level - 1) as nat)
                                * page_size((level - 1) as nat)) as u64,
                            level: (level - 1) as u64,
                            attrs: old(self)@(va)->0.attrs,
                        },
                    )
                } else {
                    old(self)@(v)
                },
            r is Err ==> forall|v: u64| #[trigger] final(self)@(v) == old(self)@(v),
            forall|v: u64, l: nat| #[trigger] old(self).slot(v, l) ==> final(self).slot(v, l),
            forall|v: u64| #[trigger]
                spec::keeps_tables::<F>(
                    old(self).contents(),
                    final(self).contents(),
                    old(self).spec_root(),
                    old(self).spec_levels() as nat,
                    v,
                ),
            r is Ok ==> spec::steps(
                old(self).history(),
                final(self).history(),
                old(self).contents(),
                final(self).contents(),
            ),
            r is Err ==> final(self).history() == old(self).history(),
            old(self).synced() ==> final(self).synced(),
            old(self).synced() ==> spec::disciplined::<F>(
                final(self).history(),
                old(self).history().len() - 1,
                old(self).spec_root(),
                old(self).spec_levels() as nat,
                old(self).spec_max_leaf() as nat,
                old(self).spec_max_phys(),
            ),
            old(self).synced() ==> spec::growing(
                final(self).history(),
                old(self).history().len() - 1,
            ),
    {
        proof {
            self.lemma_keeps(self.contents());
            if self.synced() {
                self.lemma_disciplined_start();
            }
        }
        let table = self.table_of(va, level);
        let i = index(va, level);
        // The entry maps the page that maps `va`, by `table_of`.
        if let Entry::Page { addr, attrs } = F::decode(self.mem.read(table, i), level) {
            let ghost pre = *self;
            let ghost pre_used = alloc.used();
            proof {
                pre.lemma_entry(table, i as int);
            }
            let child = match alloc.alloc() {
                Some(f) => f,
                None => return Err(Error::OutOfMemory),
            };
            if child >= self.max_phys {
                alloc.release(child);
                proof {
                    assert(alloc.used() =~= pre_used);
                }
                return Err(Error::OutOfMemory);
            }
            self.mem.adopt(child);
            let ghost allocated = self.mem.contents();
            let ghost adopted = self.mem.history();
            fill::<F, M>(&mut self.mem, child, level - 1, addr, attrs);
            let ghost filled = self.mem.history();
            let link = F::encode(Entry::Table { addr: child }, level);
            self.mem.write(table, i, link);
            self.nodes = Ghost(
                self.nodes@.insert(
                    child,
                    Node { level: (level - 1) as nat, parent: table, index: i as nat },
                ),
            );
            proof {
                assert forall|x: u64| #[trigger]
                    pre.nodes@.contains_key(x) && x != table implies self.contents()[x]
                    == pre.contents()[x] by {
                    assert(pre.node_ok(x));
                    assert(allocated.contains_key(x));
                }
                assert(pre.node_ok(table));
                assert(allocated.contains_key(table));
                assert(self.contents().dom() =~= pre.contents().dom().insert(child));
                assert forall|j: int| 0 <= j < 512 implies pre.leaf_ok(
                    #[trigger] self.contents()[child][j],
                    (level - 1) as nat,
                ) by {
                    proofs::lemma_sub_page(addr as nat, level as nat, j);
                }
                pre.lemma_write_link(*self, table, i as int, link, child);
                pre.lemma_write_slots(*self, table, i as int, link);
                assert(self.frames() =~= pre.frames().insert(child));
                assert(alloc.used().difference(self.frames()) =~= pre_used.difference(
                    pre.frames(),
                ));
                assert forall|v: u64| #[trigger]
                    self@(v) == if spec::same_page(v, va, level as nat, self.levels as nat) {
                        Some(
                            Leaf {
                                addr: (addr + table_index(v, (level - 1) as nat) * page_size(
                                    (level - 1) as nat,
                                )) as u64,
                                level: (level - 1) as u64,
                                attrs,
                            },
                        )
                    } else {
                        old(self)@(v)
                    } by {
                    pre.lemma_uses(va, table, v);
                    proofs::lemma_index(v, (level - 1) as nat);
                }
                assert(pre.keeps_links(self.contents()));
                pre.lemma_keeps(self.contents());
                // Until the link, every memory holds the tables as they were, and the frame that
                // they don't link yet: adopted, then filled.
                let n = pre.history().len();
                assert(allocated.remove(child) =~= pre.contents());
                assert forall|k: int|
                    n <= k < self.history().len() - 1 implies pre.contents().submap_of(
                    #[trigger] self.history()[k],
                ) by {
                    assert(self.history()[k] == filled[k]);
                    if k == n {
                        assert(filled[k] == adopted[k]);
                    }
                }
                assert forall|k: int| 0 <= k < n implies #[trigger] self.history()[k]
                    == pre.history()[k] by {
                    assert(filled[k] == adopted[k]);
                }
                assert(self.history().subrange(0, n as int) =~= pre.history());
                // Each change but the link only adds or fills the new frame; the link keeps the
                // tables.
                if pre.synced() {
                    let h = self.history();
                    assert forall|k: int|
                        n - 1 <= k < h.len() - 1 implies #[trigger] spec::step_ok::<F>(
                        h,
                        k,
                        pre.spec_root(),
                        pre.spec_levels() as nat,
                        pre.spec_max_leaf() as nat,
                        pre.spec_max_phys(),
                    ) by {
                        if k < h.len() - 2 {
                            if k == n - 1 {
                                assert(h[k] == pre.history()[k]);
                            }
                            pre.lemma_step_supermap(h, k);
                        } else {
                            pre.lemma_step_core(*self, h, k);
                        }
                    }
                    proofs::lemma_disciplined_extend::<F>(
                        pre.history(),
                        n - 1,
                        h,
                        pre.spec_root(),
                        pre.spec_levels() as nat,
                        pre.spec_max_leaf() as nat,
                        pre.spec_max_phys(),
                    );
                    // Adopting `child` adds it, and filling it and linking it keep the frames.
                    assert forall|j: int| n - 1 <= j < h.len() - 1 implies #[trigger] h[j].dom()
                        <= h[j + 1].dom() by {
                        if j == n - 1 {
                            assert(h[j] == pre.history()[j]);
                            assert(h[j + 1] == allocated) by {
                                assert(filled[j + 1] == adopted[j + 1]);
                            }
                        } else if j < filled.len() - 1 {
                            assert(h[j] == filled[j] && h[j + 1] == filled[j + 1]);
                            if j == n {
                                assert(filled[j] == adopted[j]);
                            }
                        } else {
                            assert(h[j] == filled[j] && h[j + 1] == self.contents());
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// The last table that the walk of `va` reaches, its level, and unless it's the root, the
    /// table and the index of the entry that reference it.
    fn last(&self, va: u64) -> (r: (u64, u64, u64, u64))
        requires
            self.wf(),
        ensures
            self.has_node(r.0, r.1 as nat),
            spec::visits::<F>(self.contents(), self.root, self.levels as nat, va, r.0),
            !(F::interp(
                self.contents()[r.0][table_index(va, r.1 as nat) as int],
                r.1 as nat,
            ) is Table),
            r.0 != self.root ==> self.nodes@[r.0].parent == r.2 && self.nodes@[r.0].index == r.3,
    {
        let mut table = self.root;
        let mut level = self.levels;
        let mut parent: u64 = 0;
        let mut at: u64 = 0;
        loop
            invariant
                self.wf(),
                1 <= level <= self.levels,
                self.has_node(table, level as nat),
                spec::visits::<F>(self.contents(), self.root, self.levels as nat, va, table),
                table != self.root ==> self.nodes@[table].parent == parent
                    && self.nodes@[table].index == at,
            decreases level,
        {
            let i = index(va, level);
            let entry = self.mem.read(table, i);
            proof {
                self.lemma_entry(table, i as int);
            }
            if let Entry::Table { addr } = F::decode(entry, level) {
                proof {
                    self.lemma_visits_next(self.root, self.levels as nat, va, table, addr);
                    assert(self.node_ok(addr));
                }
                parent = table;
                at = i;
                table = addr;
                level -= 1;
            } else {
                return (table, level, parent, at);
            }
        }
    }

    /// Whether every entry of table `t`, at `level`, is absent.
    fn empty_at(&self, t: u64, level: u64) -> (r: bool)
        requires
            self.wf(),
            self.has_node(t, level as nat),
        ensures
            r == self.empty(t),
    {
        proof {
            assert(self.node_ok(t));
        }
        let mut i: u64 = 0;
        while i < 512
            invariant
                self.wf(),
                self.has_node(t, level as nat),
                self.node_ok(t),
                i <= 512,
                forall|j: int|
                    0 <= j < i ==> F::interp(
                        #[trigger] self.contents()[t][j],
                        level as nat,
                    ) is Absent,
            decreases 512 - i,
        {
            if let Entry::Absent = F::decode(self.mem.read(t, i), level) {
                i += 1;
            } else {
                return false;
            }
        }
        true
    }

    /// Removes the empty tables but the root on the walk of `va`, bottom up, and gives their
    /// frames back to `alloc`, so that after `unmap` or a failed `map` at `va`, every table but
    /// the root maps something again. It takes the slots in those tables away with them, so a
    /// table whose pages come back with `remap` doesn't prune.
    ///
    /// The frames go back to `alloc` at once, though processors may still cache the links to these
    /// tables, or be walking them. If hardware uses the tables, the caller must keep anything from
    /// reusing the frames until every processor that may cache or walk them has invalidated its
    /// translations, as hv's unmaps do before they release hv's lock. Meanwhile, every memory that
    /// it goes through translates each address as before.
    pub fn prune<A: FrameAlloc>(&mut self, alloc: &mut A, va: u64)
        requires
            old(self).wf(),
            old(self).pruned_but(va),
            old(alloc).inv(),
            old(self).frames() <= old(alloc).used(),
        ensures
            final(self).wf(),
            final(self).same_shape(old(self)),
            final(self).pruned(),
            final(alloc).inv(),
            final(self).frames() <= old(self).frames(),
            final(self).frames() <= final(alloc).used(),
            final(alloc).used().difference(final(self).frames()) == old(alloc).used().difference(
                old(self).frames(),
            ),
            forall|v: u64| #[trigger] final(self)@(v) == old(self)@(v),
            old(self).history().len() <= final(self).history().len(),
            forall|k: int|
                0 <= k < old(self).history().len() ==> #[trigger] final(self).history()[k] == old(
                    self,
                ).history()[k],
            forall|k: int, v: u64|
                old(self).history().len() <= k < final(self).history().len()
                    ==> #[trigger] spec::walk::<F>(
                    final(self).history()[k],
                    old(self).spec_root(),
                    old(self).spec_levels() as nat,
                    v,
                ) == old(self)@(v),
            old(self).synced() ==> final(self).synced(),
            old(self).synced() ==> spec::disciplined::<F>(
                final(self).history(),
                old(self).history().len() - 1,
                old(self).spec_root(),
                old(self).spec_levels() as nat,
                old(self).spec_max_leaf() as nat,
                old(self).spec_max_phys(),
            ),
            old(self).synced() ==> spec::shrinking(
                final(self).history(),
                old(self).history().len() - 1,
            ),
    {
        proof {
            if self.synced() {
                self.lemma_disciplined_start();
            }
        }
        loop
            invariant
                self.wf(),
                self.same_shape(old(self)),
                self.pruned_but(va),
                alloc.inv(),
                self.frames() <= old(self).frames(),
                self.frames() <= alloc.used(),
                alloc.used().difference(self.frames()) == old(alloc).used().difference(
                    old(self).frames(),
                ),
                forall|v: u64| #[trigger] self@(v) == old(self)@(v),
                old(self).history().len() <= self.history().len(),
                forall|k: int|
                    0 <= k < old(self).history().len() ==> #[trigger] self.history()[k] == old(
                        self,
                    ).history()[k],
                forall|k: int, v: u64|
                    old(self).history().len() <= k < self.history().len()
                        ==> #[trigger] spec::walk::<F>(
                        self.history()[k],
                        self.root,
                        self.levels as nat,
                        v,
                    ) == old(self)@(v),
                old(self).synced() ==> self.synced(),
                old(self).synced() ==> spec::disciplined::<F>(
                    self.history(),
                    old(self).history().len() - 1,
                    old(self).spec_root(),
                    old(self).spec_levels() as nat,
                    old(self).spec_max_leaf() as nat,
                    old(self).spec_max_phys(),
                ),
                old(self).synced() ==> spec::shrinking(
                    self.history(),
                    old(self).history().len() - 1,
                ),
            decreases self.nodes@.len(),
        {
            let (t, level, parent, at) = self.last(va);
            proof {
                self.lemma_pruned_last(va, t);
            }
            if t == self.root || !self.empty_at(t, level) {
                return;
            }
            let ghost pre = *self;
            let ghost pre_used = alloc.used();
            proof {
                assert(self.node_ok(t));
                assert(self.node_ok(parent));
            }
            let absent = F::encode(Entry::Absent, level + 1);
            self.mem.write(parent, at, absent);
            let ghost unlinked = self.mem.contents();
            let ghost unlinked_h = self.mem.history();
            self.mem.forget(t);
            alloc.release(t);
            self.nodes = Ghost(self.nodes@.remove(t));
            proof {
                pre.lemma_unlink(*self, t, absent);
                pre.lemma_visits_parent(pre.root, pre.levels as nat, va, t);
                // The memory between the two steps still holds `t`, which nothing links anymore.
                assert(self.contents().submap_of(unlinked));
                self.lemma_walk_supermap(unlinked);
                assert forall|k: int, v: u64|
                    old(self).history().len() <= k
                        < self.history().len() implies #[trigger] spec::walk::<F>(
                    self.history()[k],
                    self.root,
                    self.levels as nat,
                    v,
                ) == old(self)@(v) by {
                    assert(self@(v) == pre@(v));
                    if k == pre.history().len() {
                        assert(self.history()[k] == unlinked);
                    } else if k > pre.history().len() {
                        assert(self.history()[k] == self.contents());
                    } else {
                        assert(self.history()[k] == pre.history()[k]);
                    }
                }
                assert forall|x: u64| #[trigger]
                    self.nodes@.contains_key(x) && x != self.root && self.empty(
                        x,
                    ) implies spec::visits::<F>(
                    self.contents(),
                    self.root,
                    self.levels as nat,
                    va,
                    x,
                ) by {
                    if x != parent {
                        assert(self.contents()[x] == pre.contents()[x]);
                    }
                }
                assert(self.frames() =~= pre.frames().remove(t));
                assert(alloc.used().difference(self.frames()) =~= pre_used.difference(
                    pre.frames(),
                ));
                // The unlink drops `t`, which the next change removes.
                if old(self).synced() {
                    let h = self.history();
                    let k = pre.history().len() - 1;
                    assert(h[k] == pre.history()[k]);
                    pre.lemma_step_unlink(*self, h, k, t, absent);
                    assert forall|j: int| 0 <= j < pre.history().len() implies #[trigger] h[j]
                        == pre.history()[j] by {
                        assert(h[j] == unlinked_h[j]);
                    }
                    proofs::lemma_disciplined_extend::<F>(
                        pre.history(),
                        old(self).history().len() - 1,
                        h,
                        pre.spec_root(),
                        pre.spec_levels() as nat,
                        pre.spec_max_leaf() as nat,
                        pre.spec_max_phys(),
                    );
                    // The unlink keeps the frames, and the next change gives `t` up.
                    assert(unlinked.dom() =~= pre.contents().dom());
                    assert forall|j: int|
                        old(self).history().len() - 1 <= j < h.len() - 1 implies h[j + 1].dom()
                        <= #[trigger] h[j].dom() by {
                        if j < k {
                            assert(h[j] == pre.history()[j] && h[j + 1] == pre.history()[j + 1]);
                        } else if j == k {
                            assert(h[j + 1] == unlinked);
                        } else {
                            assert(h[j] == unlinked && h[j + 1] == self.contents());
                        }
                    }
                }
            }
        }
    }

    /// Whether the table maps nothing, which a pruned table shows in its root's entries.
    pub fn is_empty(&self) -> (r: bool)
        requires
            self.wf(),
            self.pruned(),
        ensures
            r == forall|va: u64| #[trigger] self@(va) is None,
    {
        let r = self.empty_at(self.root, self.levels);
        proof {
            if r {
                assert forall|va: u64| #[trigger] self@(va) is None by {
                    proofs::lemma_index(va, self.levels as nat);
                }
            } else if forall|va: u64| #[trigger] self@(va) is None {
                self.lemma_empty();
            }
        }
        r
    }
}

} // verus!
