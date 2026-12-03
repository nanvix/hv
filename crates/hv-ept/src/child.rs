// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The children's address spaces: EPTs whose 4 KiB pages translate guest frames to host frames,
//! with tables that come and go as the mappings need them.

use vstd::prelude::*;

use hv_paging::ept::Ept;
use hv_paging::mem::{FrameAlloc, TableMem};
use hv_paging::table::PageTable;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The end of a child's guest frames: 4-level EPT translates guest-physical addresses below
/// 256 TiB.
pub const MAX_GFN: u64 = 0x10_0000_0000;

/// The access rights of a guest page.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rights {
    pub read: bool,
    pub write: bool,
    pub execute: bool,
}

/// What a guest frame translates to: a host frame, with its rights.
pub struct Page {
    pub frame: nat,
    pub rights: Rights,
}

/// The allocator has no frame left for a table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoMemory;

/// A child's address space: an EPT whose 4 KiB pages translate guest frames to host frames. Its
/// pages are write-back, and the child's PAT applies to them only on processors that self-snoop;
/// elsewhere IPAT is set (docs/abi.md, "Memory"). Its tables come from the allocator that each
/// change takes, and go back to it when they empty, so an address space that maps nothing holds
/// only its root table. It never invalidates what processors cache.
pub struct ChildEpt<M: TableMem> {
    table: PageTable<Ept, M>,
    #[allow(dead_code)]
    guest_pat: bool,
    #[allow(dead_code)]
    pages: Ghost<Map<nat, Page>>,
}

impl<M: TableMem> ChildEpt<M> {
    /// An empty address space in `mem`, which holds no table, with its root table from `alloc`.
    /// Its tables and the frames that it maps lie below 2^`maxphyaddr`, and `guest_pat` says
    /// whether the child's PAT applies: whether the processor self-snoops.
    pub fn new<A: FrameAlloc>(mem: M, alloc: &mut A, maxphyaddr: u64, guest_pat: bool) -> (r:
        Result<Self, NoMemory>)
        requires
            mem.inv(),
            mem.contents().dom() =~= Set::<u64>::empty(),
            old(alloc).inv(),
            36 <= maxphyaddr <= 52,
        ensures
            final(alloc).inv(),
            r matches Ok(c) ==> {
                &&& c.wf()
                &&& c.view().is_empty()
                &&& c.max_frame() == spec::frames_below(maxphyaddr)
                &&& c.tables() == Set::<u64>::empty().insert(c.spec_root())
                &&& !old(alloc).used().contains(c.spec_root())
                &&& final(alloc).used() == old(alloc).used().insert(c.spec_root())
            },
            r is Err ==> final(alloc).used() == old(alloc).used(),
    {
        proof {
            proofs::lemma_frames_below(maxphyaddr);
        }
        let max_phys = 1u64 << maxphyaddr;
        match PageTable::new(mem, alloc, 4, 1, max_phys) {
            Ok(table) => {
                let c = ChildEpt { table, guest_pat, pages: Ghost(Map::empty()) };
                proof {
                    assert(c.pages@.is_empty());
                }
                Ok(c)
            },
            Err(_) => Err(NoMemory),
        }
    }

    /// The physical address of the root table, which the EPT pointer names.
    pub fn root(&self) -> (root: u64)
        ensures
            root == self.spec_root(),
    {
        self.table.root()
    }

    /// Whether the address space translates no guest frame.
    pub fn is_empty(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.view().is_empty(),
    {
        proof {
            self.lemma_view_empty();
        }
        self.table.is_empty()
    }

    /// The host frame that guest frame `gfn` translates to, and its rights, if it's mapped.
    pub fn lookup(&self, gfn: u64) -> (r: Option<(u64, Rights)>)
        requires
            self.wf(),
        ensures
            match r {
                Some((frame, rights)) => {
                    &&& self.view().contains_key(gfn as nat)
                    &&& self.view()[gfn as nat] == (Page { frame: frame as nat, rights })
                },
                None => !self.view().contains_key(gfn as nat),
            },
    {
        if gfn >= MAX_GFN {
            return None;
        }
        let gpa = gfn * 0x1000;
        proof {
            proofs::lemma_gpa(gfn);
        }
        let leaf = self.table.lookup(gpa)?;
        let rights = Rights {
            read: leaf.attrs.read,
            write: leaf.attrs.write,
            execute: leaf.attrs.execute,
        };
        Some((leaf.addr / 0x1000, rights))
    }

    /// Gives the root table back to `alloc`: an address space that maps nothing holds no other
    /// table.
    pub fn destroy<A: FrameAlloc>(self, alloc: &mut A)
        requires
            self.wf(),
            self.view().is_empty(),
            old(alloc).inv(),
            self.tables() <= old(alloc).used(),
        ensures
            final(alloc).inv(),
            final(alloc).used() == old(alloc).used().difference(self.tables()),
    {
        proof {
            self.lemma_view_empty();
            self.table.lemma_empty();
        }
        alloc.release(self.table.root());
        proof {
            assert(alloc.used() =~= old(alloc).used().difference(self.tables()));
        }
    }
}

} // verus!
