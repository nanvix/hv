// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The children's address spaces: EPTs whose 4 KiB and 2 MiB pages translate guest frames to host
//! frames, with tables that come and go as the mappings need them.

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

broadcast use vstd::set_lib::range_set_properties;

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

/// A child's address space: an EPT whose pages translate guest frames to host frames, 4 KiB at a
/// time or as large pages, each of which maps 512 contiguous guest frames, from a multiple of
/// 512, to as many contiguous host frames as one 2 MiB page, which is never split. Its pages are
/// write-back, and the child's PAT applies to them only on processors that self-snoop; elsewhere
/// IPAT is set (docs/abi.md, "Memory"). Its tables come from the allocator that each change
/// takes, and go back to it when they empty, so an address space that maps nothing holds only
/// its root table. It never invalidates what processors cache.
pub struct ChildEpt<M: TableMem> {
    table: PageTable<Ept, M>,
    guest_pat: bool,
    /// The translations, by guest frame, those of the large pages included.
    #[allow(dead_code)]
    pages: Ghost<Map<nat, Page>>,
    /// The first guest frames of the large pages.
    #[allow(dead_code)]
    large: Ghost<Set<nat>>,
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
        mark: false,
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
        match PageTable::new(mem, alloc, 4, 2, max_phys) {
            Ok(table) => {
                let c = ChildEpt {
                    table,
                    guest_pat,
                    pages: Ghost(Map::empty()),
                    large: Ghost(Set::empty()),
                };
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

    /// The host frame that guest frame `gfn` translates to, and its rights, if it's mapped, by a
    /// 4 KiB page or a large one.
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
            proof {
                proofs::lemma_large_base(gfn as nat, 0);
            }
            return None;
        }
        let gpa = gfn * 0x1000;
        proof {
            proofs::lemma_gpa(gfn);
            proofs::lemma_large_base(gfn as nat, 0);
        }
        let leaf = self.table.lookup(gpa)?;
        let rights = Rights {
            read: leaf.attrs.read,
            write: leaf.attrs.write,
            execute: leaf.attrs.execute,
        };
        if leaf.level == 2 {
            Some((leaf.addr / 0x1000 + gfn % 512, rights))
        } else {
            Some((leaf.addr / 0x1000, rights))
        }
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
            final(self).large() == old(self).large(),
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
                self.large@,
                self.guest_pat,
                x,
            ) by {
                proofs::lemma_same_gfn(x, gfn);
            }
        }
        Ok(())
    }

    /// Unmaps guest frame `gfn`, if it's mapped, which a large page doesn't, and returns the host
    /// frame that it translated to. It needs no memory, and gives the tables that empty back to
    /// `alloc`.
    pub fn unmap<A: FrameAlloc>(&mut self, alloc: &mut A, gfn: u64) -> (r: Option<u64>)
        requires
            old(self).wf(),
            old(alloc).inv(),
            old(self).tables() <= old(alloc).used(),
            !old(self).large().contains(spec::large_base(gfn as nat)),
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
            final(self).large() == old(self).large(),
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
                self.large@,
                self.guest_pat,
                x,
            ) by {
                proofs::lemma_same_gfn(x, gfn);
            }
        }
        Some(leaf.addr / 0x1000)
    }

    /// Gives guest frame `gfn`, which is mapped, and not by a large page, the rights `rights`,
    /// which include read. It needs no memory.
    pub fn protect(&mut self, gfn: u64, rights: Rights)
        requires
            old(self).wf(),
            old(self).view().contains_key(gfn as nat),
            !old(self).large().contains(spec::large_base(gfn as nat)),
            rights.read,
        ensures
            final(self).wf(),
            final(self).same(old(self)),
            final(self).tables() == old(self).tables(),
            final(self).view() == old(self).view().insert(
                gfn as nat,
                Page { frame: old(self).view()[gfn as nat].frame, rights },
            ),
            final(self).large() == old(self).large(),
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
                self.large@,
                self.guest_pat,
                x,
            ) by {
                proofs::lemma_same_gfn(x, gfn);
            }
        }
    }

    /// Maps the 512 guest frames from `gfn`, none of which is mapped, to the 512 host frames from
    /// `frame`, with `rights`, which include read, as one large page: `gfn` and `frame` are
    /// multiples of 512. The tables that it adds come from `alloc`. It fails with `NoMemory`, and
    /// the translations are unchanged, if `alloc` runs out, which gives back the tables that it
    /// added, or if the host frames reach 2^MAXPHYADDR, where the EPT can't reach them. The large
    /// page is one 2 MiB EPT leaf, so every processor that runs the child must support 2 MiB EPT
    /// pages (bit 16 of IA32_VMX_EPT_VPID_CAP); otherwise it would find an EPT misconfiguration.
    pub fn map_large<A: FrameAlloc>(
        &mut self,
        alloc: &mut A,
        gfn: u64,
        frame: u64,
        rights: Rights,
    ) -> (r: Result<(), NoMemory>)
        requires
            old(self).wf(),
            old(alloc).inv(),
            old(self).tables() <= old(alloc).used(),
            gfn % 512 == 0,
            frame % 512 == 0,
            gfn + 512 <= MAX_GFN,
            forall|g: nat| gfn <= g < gfn + 512 ==> !#[trigger] old(self).view().contains_key(g),
            rights.read,
        ensures
            final(self).wf(),
            final(self).same(old(self)),
            final(alloc).inv(),
            final(self).tables() <= final(alloc).used(),
            final(alloc).used().difference(final(self).tables()) == old(alloc).used().difference(
                old(self).tables(),
            ),
            r is Ok ==> {
                &&& final(self).view() == old(self).view().union_prefer_right(
                    spec::large_pages(gfn as nat, frame as nat, rights),
                )
                &&& final(self).large() == old(self).large().insert(gfn as nat)
            },
            r is Err ==> final(self).view() == old(self).view() && final(self).large() == old(
                self,
            ).large(),
            frame + 512 > old(self).max_frame() ==> r is Err,
    {
        let frames = self.table.max_phys() / 0x1000;
        if frame >= frames || frames - frame < 512 {
            return Err(NoMemory);
        }
        let gpa = gfn * 0x1000;
        let a = attrs(rights, self.guest_pat);
        proof {
            proofs::lemma_gpa(gfn);
            assert(frame * 0x1000 + 0x20_0000 <= self.table.spec_max_phys());
        }
        // No table is in the way, since the guest frames are unmapped and the tables pruned, so
        // `map` fails only when `alloc` runs out; its contract doesn't say so, and either failure
        // is reported as `NoMemory`.
        if self.table.map(alloc, gpa, 2, frame * 0x1000, a).is_err() {
            self.table.prune(alloc, gpa);
            return Err(NoMemory);
        }
        let ghost pages = spec::large_pages(gfn as nat, frame as nat, rights);
        self.pages = Ghost(self.pages@.union_prefer_right(pages));
        self.large = Ghost(self.large@.insert(gfn as nat));
        proof {
            assert(!old(self).large@.contains(gfn as nat)) by {
                assert(!old(self).view().contains_key(gfn as nat));
            }
            assert forall|g: nat| #[trigger]
                self.large@.contains(spec::large_base(g)) implies self.pages@.contains_key(g)
                && self.pages@[g] == (Page {
                frame: self.pages@[spec::large_base(g)].frame + g % 512,
                rights: self.pages@[spec::large_base(g)].rights,
            }) by {
                proofs::lemma_large_base(g, gfn as nat);
                proofs::lemma_large_base(spec::large_base(g), gfn as nat);
            }
            assert forall|x: u64| x < GPA_END implies #[trigger] self.table@(x) == spec::leaf(
                self.pages@,
                self.large@,
                self.guest_pat,
                x,
            ) by {
                proofs::lemma_same_large(x, gfn);
                proofs::lemma_large_base(spec::gfn(x), gfn as nat);
                proofs::lemma_large_base(spec::large_base(spec::gfn(x)), gfn as nat);
            }
        }
        Ok(())
    }

    /// Unmaps the large page from guest frame `gfn`, if there's one, and returns its first host
    /// frame. It needs no memory, and gives the tables that empty back to `alloc`.
    pub fn unmap_large<A: FrameAlloc>(&mut self, alloc: &mut A, gfn: u64) -> (r: Option<u64>)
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
            match r {
                Some(frame) => {
                    &&& old(self).large().contains(gfn as nat)
                    &&& old(self).view()[gfn as nat].frame == frame as nat
                    &&& final(self).view() == old(self).view().remove_keys(
                        spec::large_range(gfn as nat),
                    )
                    &&& final(self).large() == old(self).large().remove(gfn as nat)
                },
                None => {
                    &&& !old(self).large().contains(gfn as nat)
                    &&& final(self).view() == old(self).view()
                    &&& final(self).large() == old(self).large()
                },
            },
    {
        proof {
            assert(gfn & 0x1ff == 0 <==> gfn % 512 == 0) by (bit_vector);
        }
        if gfn >= MAX_GFN || gfn & 0x1ff != 0 {
            return None;
        }
        let gpa = gfn * 0x1000;
        proof {
            proofs::lemma_gpa(gfn);
            proofs::lemma_large_base(gfn as nat, gfn as nat);
        }
        let leaf = self.table.lookup(gpa)?;
        if leaf.level != 2 {
            return None;
        }
        self.table.unmap(gpa, 2);
        self.table.prune(alloc, gpa);
        self.pages = Ghost(self.pages@.remove_keys(spec::large_range(gfn as nat)));
        self.large = Ghost(self.large@.remove(gfn as nat));
        proof {
            assert forall|g: nat| #[trigger]
                self.large@.contains(spec::large_base(g)) implies self.pages@.contains_key(g)
                && self.pages@[g] == (Page {
                frame: self.pages@[spec::large_base(g)].frame + g % 512,
                rights: self.pages@[spec::large_base(g)].rights,
            }) by {
                proofs::lemma_large_base(g, gfn as nat);
                proofs::lemma_large_base(spec::large_base(g), gfn as nat);
            }
            assert forall|x: u64| x < GPA_END implies #[trigger] self.table@(x) == spec::leaf(
                self.pages@,
                self.large@,
                self.guest_pat,
                x,
            ) by {
                proofs::lemma_same_large(x, gfn);
                proofs::lemma_large_base(spec::gfn(x), gfn as nat);
                proofs::lemma_large_base(spec::large_base(spec::gfn(x)), gfn as nat);
            }
        }
        Some(leaf.addr / 0x1000)
    }

    /// Gives the large page from guest frame `gfn` the rights `rights`, which include read. It
    /// needs no memory.
    pub fn protect_large(&mut self, gfn: u64, rights: Rights)
        requires
            old(self).wf(),
            old(self).large().contains(gfn as nat),
            rights.read,
        ensures
            final(self).wf(),
            final(self).same(old(self)),
            final(self).tables() == old(self).tables(),
            final(self).large() == old(self).large(),
            final(self).view() == old(self).view().union_prefer_right(
                spec::large_pages(gfn as nat, old(self).view()[gfn as nat].frame, rights),
            ),
    {
        let gpa = gfn * 0x1000;
        let a = attrs(rights, self.guest_pat);
        proof {
            proofs::lemma_gpa(gfn);
            proofs::lemma_large_base(gfn as nat, gfn as nat);
        }
        self.table.protect(gpa, 2, a);
        let ghost pages = spec::large_pages(gfn as nat, self.pages@[gfn as nat].frame, rights);
        self.pages = Ghost(self.pages@.union_prefer_right(pages));
        proof {
            assert forall|g: nat| #[trigger]
                self.pages@.contains_key(g) implies self.pages@[g].frame < self.max_frame() by {
                proofs::lemma_large_base(g, gfn as nat);
                if pages.contains_key(g) {
                    assert(old(self).large@.contains(spec::large_base(g)));
                }
            }
            assert forall|g: nat| #[trigger]
                self.large@.contains(spec::large_base(g)) implies self.pages@.contains_key(g)
                && self.pages@[g] == (Page {
                frame: self.pages@[spec::large_base(g)].frame + g % 512,
                rights: self.pages@[spec::large_base(g)].rights,
            }) by {
                proofs::lemma_large_base(g, gfn as nat);
                proofs::lemma_large_base(spec::large_base(g), gfn as nat);
            }
            assert forall|x: u64| x < GPA_END implies #[trigger] self.table@(x) == spec::leaf(
                self.pages@,
                self.large@,
                self.guest_pat,
                x,
            ) by {
                proofs::lemma_same_large(x, gfn);
                proofs::lemma_large_base(spec::gfn(x), gfn as nat);
                proofs::lemma_large_base(spec::large_base(spec::gfn(x)), gfn as nat);
            }
        }
    }

    /// The first guest frame of the large page that maps guest frame `gfn`, if a large page does.
    pub fn large_base(&self, gfn: u64) -> (r: Option<u64>)
        requires
            self.wf(),
        ensures
            match r {
                Some(base) => {
                    &&& base as nat == spec::large_base(gfn as nat)
                    &&& self.large().contains(base as nat)
                },
                None => !self.large().contains(spec::large_base(gfn as nat)),
            },
    {
        proof {
            proofs::lemma_large_base(gfn as nat, 0);
        }
        if gfn >= MAX_GFN {
            return None;
        }
        proof {
            proofs::lemma_gpa(gfn);
        }
        let leaf = self.table.lookup(gfn * 0x1000)?;
        if leaf.level == 2 {
            Some(gfn - gfn % 512)
        } else {
            None
        }
    }

    /// Whether any of the 512 guest frames from `gfn`, a multiple of 512, is mapped, by a large
    /// page or by 4 KiB pages. It reads one entry per level at most, rather than looking each
    /// frame up.
    pub fn maps_any(&self, gfn: u64) -> (r: bool)
        requires
            self.wf(),
            gfn % 512 == 0,
        ensures
            r == exists|g: nat|
                spec::large_range(gfn as nat).contains(g) && #[trigger] self.view().contains_key(g),
    {
        if gfn >= MAX_GFN {
            proof {
                assert forall|g: nat|
                    spec::large_range(gfn as nat).contains(
                        g,
                    ) implies !#[trigger] self.view().contains_key(g) by {}
            }
            return false;
        }
        proof {
            proofs::lemma_gpa(gfn);
            self.lemma_maps_any(gfn);
        }
        self.table.maps_any(gfn * 0x1000, 2)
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
            self.lemma_empty();
        }
        alloc.release(self.table.root());
        proof {
            assert(alloc.used() =~= old(alloc).used().difference(self.tables()));
        }
    }
}

} // verus!
