// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The children's address spaces: EPTs whose 4 KiB pages translate guest frames to host frames,
//! with tables that come and go as the mappings need them.

use vstd::prelude::*;

use hv_paging::ept::{Attrs, Ept};
use hv_paging::mem::{FrameAlloc, TableMem};
use hv_paging::table::PageTable;

#[cfg(verus_only)]
use crate::root::GPA_END;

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
    guest_pat: bool,
    #[allow(dead_code)]
    pages: Ghost<Map<nat, Page>>,
}

/// The attributes of a child's page with `rights`.
fn attrs(rights: Rights, guest_pat: bool) -> (a: Attrs)
    ensures
        a == spec::attrs(rights, guest_pat),
{
    Attrs {
        read: rights.read,
        write: rights.write,
        execute: rights.execute,
        memtype: 6,
        ipat: !guest_pat,
    }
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

    /// Maps guest frame `gfn`, which isn't mapped, to host frame `frame` with `rights`, which
    /// include read. The tables that it adds come from `alloc`. It fails with `NoMemory`, and the
    /// translations are unchanged, if `alloc` runs out, which gives back the tables that it
    /// added, or if `frame` lies at or above 2^MAXPHYADDR, where the EPT can't reach it.
    pub fn map<A: FrameAlloc>(&mut self, alloc: &mut A, gfn: u64, frame: u64, rights: Rights) -> (r:
        Result<(), NoMemory>)
        requires
            old(self).wf(),
            old(alloc).inv(),
            old(self).tables() <= old(alloc).used(),
            gfn < MAX_GFN,
            !old(self).view().contains_key(gfn as nat),
            rights.read,
        ensures
            final(self).wf(),
            final(self).same(old(self)),
            final(alloc).inv(),
            final(self).tables() <= final(alloc).used(),
            final(alloc).used().difference(final(self).tables()) == old(alloc).used().difference(
                old(self).tables(),
            ),
            r is Ok ==> final(self).view() == old(self).view().insert(
                gfn as nat,
                Page { frame: frame as nat, rights },
            ),
            r is Err ==> final(self).view() == old(self).view(),
            frame >= old(self).max_frame() ==> r is Err,
    {
        if frame >= self.table.max_phys() / 0x1000 {
            return Err(NoMemory);
        }
        let gpa = gfn * 0x1000;
        let a = attrs(rights, self.guest_pat);
        proof {
            proofs::lemma_gpa(gfn);
        }
        if self.table.map(alloc, gpa, 1, frame * 0x1000, a).is_err() {
            self.table.prune(alloc, gpa);
            return Err(NoMemory);
        }
        self.pages = Ghost(self.pages@.insert(gfn as nat, Page { frame: frame as nat, rights }));
        proof {
            assert forall|x: u64| x < GPA_END implies #[trigger] self.table@(x) == spec::leaf(
                self.pages@,
                self.guest_pat,
                x,
            ) by {
                proofs::lemma_same_gfn(x, gfn);
            }
        }
        Ok(())
    }

    /// Unmaps guest frame `gfn`, if it's mapped, and returns the host frame that it translated
    /// to. It needs no memory, and gives the tables that empty back to `alloc`.
    pub fn unmap<A: FrameAlloc>(&mut self, alloc: &mut A, gfn: u64) -> (r: Option<u64>)
        requires
            old(self).wf(),
            old(alloc).inv(),
            old(self).tables() <= old(alloc).used(),
        ensures
            final(self).wf(),
            final(self).same(old(self)),
            final(alloc).inv(),
            final(self).tables() <= old(self).tables(),
            final(self).tables() <= final(alloc).used(),
            final(alloc).used().difference(final(self).tables()) == old(alloc).used().difference(
                old(self).tables(),
            ),
            final(self).view() == old(self).view().remove(gfn as nat),
            match r {
                Some(frame) => {
                    &&& old(self).view().contains_key(gfn as nat)
                    &&& old(self).view()[gfn as nat].frame == frame as nat
                },
                None => !old(self).view().contains_key(gfn as nat),
            },
    {
        proof {
            assert(!self.pages@.contains_key(gfn as nat) ==> self.pages@.remove(gfn as nat)
                =~= self.pages@);
        }
        if gfn >= MAX_GFN {
            return None;
        }
        let gpa = gfn * 0x1000;
        proof {
            proofs::lemma_gpa(gfn);
        }
        let leaf = self.table.lookup(gpa)?;
        self.table.unmap(gpa, 1);
        self.table.prune(alloc, gpa);
        self.pages = Ghost(self.pages@.remove(gfn as nat));
        proof {
            assert forall|x: u64| x < GPA_END implies #[trigger] self.table@(x) == spec::leaf(
                self.pages@,
                self.guest_pat,
                x,
            ) by {
                proofs::lemma_same_gfn(x, gfn);
            }
        }
        Some(leaf.addr / 0x1000)
    }

    /// Gives guest frame `gfn`, which is mapped, the rights `rights`, which include read. It needs
    /// no memory.
    pub fn protect(&mut self, gfn: u64, rights: Rights)
        requires
            old(self).wf(),
            old(self).view().contains_key(gfn as nat),
            rights.read,
        ensures
            final(self).wf(),
            final(self).same(old(self)),
            final(self).tables() == old(self).tables(),
            final(self).view() == old(self).view().insert(
                gfn as nat,
                Page { frame: old(self).view()[gfn as nat].frame, rights },
            ),
    {
        let gpa = gfn * 0x1000;
        let a = attrs(rights, self.guest_pat);
        proof {
            proofs::lemma_gpa(gfn);
        }
        self.table.protect(gpa, 1, a);
        self.pages = Ghost(
            self.pages@.insert(gfn as nat, Page { frame: self.pages@[gfn as nat].frame, rights }),
        );
        proof {
            assert forall|x: u64| x < GPA_END implies #[trigger] self.table@(x) == spec::leaf(
                self.pages@,
                self.guest_pat,
                x,
            ) by {
                proofs::lemma_same_gfn(x, gfn);
            }
        }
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
