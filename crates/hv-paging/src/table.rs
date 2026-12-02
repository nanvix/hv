// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Page tables: a tree of tables in a [`TableMem`], whose view is the walk that hardware does.

use core::marker::PhantomData;
use vstd::prelude::*;

use crate::format::{Entry, Format};
use crate::mem::{FrameAlloc, TableMem};

#[cfg(verus_only)]
use crate::format::MAX_PHYS;
#[cfg(verus_only)]
use hv_hwspec::table::table_index;

#[cfg(verus_keep_ghost)]
mod proofs;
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

/// Sets every entry of the table at `frame`, a table at `level`, to `Absent`.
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
{
    let ghost before = mem.contents();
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
        decreases 512 - i,
    {
        mem.write(frame, i, absent);
        i += 1;
    }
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
                &&& t.spec_levels() == levels
                &&& t.spec_max_leaf() == max_leaf
                &&& t.spec_max_phys() == max_phys
                &&& forall|va: u64| #[trigger] t@(va) is None
                &&& t.frames() == Set::empty().insert(t.spec_root())
                &&& final(alloc).used() == old(alloc).used().insert(t.spec_root())
                &&& !old(alloc).used().contains(t.spec_root())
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

    /// The physical address of the root table.
    pub fn root(&self) -> (root: u64)
        ensures
            root == self.spec_root(),
    {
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
}

} // verus!
