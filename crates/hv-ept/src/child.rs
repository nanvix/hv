// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The children's address spaces: nested page tables, of any nested format (EPT on VMX, NPT on
//! SVM), whose 4 KiB and 2 MiB pages translate guest frames to host frames, with tables that come
//! and go as the mappings need them.

use vstd::prelude::*;

use hv_paging::ept::Ept;
use hv_paging::format::Entry;
use hv_paging::mem::{FrameAlloc, Load, TableMem};
use hv_paging::nested::{MemType, Nested};
use hv_paging::table::{PageTable, index};

pub use hv_paging::nested::Rights;

use crate::root::GPA_END;
#[cfg(verus_only)]
use hv_paging::table::{
    Leaf,
    spec::{disciplined, growing, same_page, shrinking, walk},
};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

broadcast use vstd::set_lib::range_set_properties;

/// The end of a child's guest frames: 4-level nested paging translates guest-physical addresses
/// below 256 TiB.
pub const MAX_GFN: u64 = 0x10_0000_0000;

/// What a guest frame translates to: a host frame, with its rights.
pub struct Page {
    pub frame: nat,
    pub rights: Rights,
}

/// The allocator has no frame left for a table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoMemory;

/// A child's address space: nested page tables of format `F` whose pages translate guest frames
/// to host frames, 4 KiB at a time or as large pages, each of which maps 512 contiguous guest
/// frames, from a multiple of 512, to as many contiguous host frames from a multiple of 512, and
/// is never split. A large page is one 2 MiB leaf, or, where processors may machine-check when a
/// translation's page size changes (iTLB multihit), one table of 512 4 KiB leaves; either way,
/// its leaves carry the format's software mark. Its pages are write-back, and the child's PAT
/// applies to them only on processors that self-snoop; elsewhere their type overrides it (EPT:
/// IPAT set; docs/abi.md, "Memory"), which only some formats can express. Its tables come from
/// the allocator that each change takes, and go back to it when they empty, so an address space
/// that maps nothing holds only its root table. It never invalidates what processors cache.
pub struct Child<F: Nested, M: TableMem> {
    table: PageTable<F, M>,
    guest_pat: bool,
    large_leaves: bool,
    /// The translations, by guest frame, those of the large pages included.
    #[allow(dead_code)]
    pages: Ghost<Map<nat, Page>>,
    /// The first guest frames of the large pages.
    #[allow(dead_code)]
    large: Ghost<Set<nat>>,
}

/// A child's address space on VMX: an EPT.
pub type ChildEpt<M> = Child<Ept, M>;

/// The attributes of a child's page with `rights`, marked if it belongs to a large page.
fn attrs<F: Nested>(rights: Rights, guest_pat: bool, mark: bool) -> (a: F::Attrs)
    requires
        rights.read,
        guest_pat || F::overrides_pat(),
    ensures
        a == spec::attrs::<F>(rights, guest_pat, mark),
        F::attrs_wf(a),
{
    proof {
        F::lemma_page(rights, MemType::WriteBack, guest_pat, mark);
    }
    F::make_page(rights, MemType::WriteBack, guest_pat, mark)
}

/// Unmaps, one at a time, the 512 4 KiB pages of `table` that the large page from guest frame
/// `gfn` covers, which a table of their own holds. That table empties, for `prune` to give back.
/// Meanwhile, each address translates as before or not at all.
fn unmap_leaves<F: Nested, M: TableMem>(table: &mut PageTable<F, M>, gfn: u64)
    requires
        old(table).wf(),
        old(table).pruned(),
        old(table).spec_levels() == 4,
        gfn % 512 == 0,
        gfn + 512 <= MAX_GFN,
        forall|x: u64|
            x < GPA_END && spec::large_base(spec::gfn(x)) == gfn ==> #[trigger] old(table)@(
                x,
            ) is Some && old(table)@(x)->0.level == 1,
    ensures
        final(table).wf(),
        final(table).same_shape(old(table)),
        final(table).frames() == old(table).frames(),
        final(table).pruned_but((gfn * 0x1000) as u64),
        forall|x: u64|
            x < GPA_END ==> #[trigger] final(table)@(x) == if spec::large_base(spec::gfn(x))
                == gfn {
                None
            } else {
                old(table)@(x)
            },
        spec::old_or_new::<F>(
            old(table).history(),
            final(table).history(),
            old(table).spec_root(),
            old(table)@,
            final(table)@,
        ),
        old(table).synced() ==> final(table).synced(),
        old(table).synced() ==> disciplined::<F>(
            final(table).history(),
            old(table).history().len() - 1,
            old(table).spec_root(),
            old(table).spec_levels() as nat,
            old(table).spec_max_leaf() as nat,
            old(table).spec_max_phys(),
        ),
        old(table).synced() ==> shrinking(final(table).history(), old(table).history().len() - 1),
{
    let gpa = gfn * 0x1000;
    let ghost after = |x: u64|
        if spec::large_base(spec::gfn(x)) == gfn {
            None
        } else {
            old(table)@(x)
        };
    proof {
        if table.synced() {
            table.lemma_disciplined_start();
        }
    }
    let mut j: u64 = 0;
    while j < 512
        invariant
            table.wf(),
            table.same_shape(old(table)),
            table.frames() == old(table).frames(),
            table.spec_levels() == 4,
            gfn % 512 == 0,
            gfn + 512 <= MAX_GFN,
            gpa == gfn * 0x1000,
            j <= 512,
            j == 0 ==> table.pruned(),
            j > 0 ==> table.pruned_but(gpa),
            old(table).synced() ==> table.synced(),
            old(table).synced() ==> disciplined::<F>(
                table.history(),
                old(table).history().len() - 1,
                old(table).spec_root(),
                old(table).spec_levels() as nat,
                old(table).spec_max_leaf() as nat,
                old(table).spec_max_phys(),
            ),
            old(table).synced() ==> shrinking(table.history(), old(table).history().len() - 1),
            forall|x: u64|
                x < GPA_END && spec::large_base(spec::gfn(x)) == gfn ==> #[trigger] old(table)@(
                    x,
                ) is Some && old(table)@(x)->0.level == 1,
            forall|x: u64|
                x < GPA_END ==> #[trigger] table@(x) == if spec::large_base(spec::gfn(x)) == gfn
                    && spec::gfn(x) % 512 < j {
                    None
                } else {
                    old(table)@(x)
                },
            forall|x: u64| #[trigger]
                after(x) == if spec::large_base(spec::gfn(x)) == gfn {
                    None
                } else {
                    old(table)@(x)
                },
            spec::old_or_new::<F>(
                old(table).history(),
                table.history(),
                old(table).spec_root(),
                old(table)@,
                after,
            ),
        decreases 512 - j,
    {
        let v = gpa + j * 0x1000;
        proof {
            proofs::lemma_gpa((gfn + j) as u64);
            proofs::lemma_large_base((gfn + j) as nat, gfn as nat);
            proofs::lemma_same_large(v, gfn);
            assert(same_page(gpa, v, 2, 4));
        }
        let ghost before = table.history();
        table.unmap(v, 1);
        proof {
            if old(table).synced() {
                hv_paging::table::proofs::lemma_disciplined_concat::<F>(
                    before,
                    old(table).history().len() - 1,
                    table.history(),
                    old(table).spec_root(),
                    old(table).spec_levels() as nat,
                    old(table).spec_max_leaf() as nat,
                    old(table).spec_max_phys(),
                );
                hv_paging::table::proofs::lemma_shrinking_concat(
                    before,
                    old(table).history().len() - 1,
                    table.history(),
                );
            }
            assert forall|x: u64| x < GPA_END implies #[trigger] table@(x) == if spec::large_base(
                spec::gfn(x),
            ) == gfn && spec::gfn(x) % 512 < j + 1 {
                None
            } else {
                old(table)@(x)
            } by {
                proofs::lemma_same_gfn(x, (gfn + j) as u64);
                proofs::lemma_large_base(spec::gfn(x), gfn as nat);
            }
            assert forall|k: int, x: u64|
                old(table).history().len() <= k < table.history().len() && x
                    < GPA_END implies #[trigger] walk::<F>(
                table.history()[k],
                old(table).spec_root(),
                4,
                x,
            ) == old(table)@(x) || walk::<F>(table.history()[k], old(table).spec_root(), 4, x)
                == after(x) by {
                if k == before.len() {
                    assert(table@(x) == walk::<F>(
                        table.history()[k],
                        old(table).spec_root(),
                        4,
                        x,
                    ));
                }
            }
        }
        j += 1;
    }
    proof {
        assert forall|k: int, x: u64|
            old(table).history().len() <= k < table.history().len() && x
                < GPA_END implies #[trigger] walk::<F>(
            table.history()[k],
            old(table).spec_root(),
            4,
            x,
        ) == old(table)@(x) || walk::<F>(table.history()[k], old(table).spec_root(), 4, x)
            == table@(x) by {
            assert(after(x) == table@(x));
        }
    }
}

/// Gives the 512 4 KiB pages of `table` that the large page from guest frame `gfn` covers, which
/// a table of their own holds, the attributes `a`, one at a time. Meanwhile, each address
/// translates with its old attributes or its new ones.
fn protect_leaves<F: Nested, M: TableMem>(table: &mut PageTable<F, M>, gfn: u64, a: F::Attrs)
    requires
        old(table).wf(),
        old(table).pruned(),
        old(table).spec_levels() == 4,
        gfn % 512 == 0,
        gfn + 512 <= MAX_GFN,
        F::attrs_wf(a),
        forall|x: u64|
            x < GPA_END && spec::large_base(spec::gfn(x)) == gfn ==> #[trigger] old(table)@(
                x,
            ) is Some && old(table)@(x)->0.level == 1,
    ensures
        final(table).wf(),
        final(table).same_shape(old(table)),
        final(table).frames() == old(table).frames(),
        final(table).pruned(),
        forall|x: u64|
            x < GPA_END ==> #[trigger] final(table)@(x) == if spec::large_base(spec::gfn(x))
                == gfn {
                Some(Leaf { addr: old(table)@(x)->0.addr, level: 1, attrs: a })
            } else {
                old(table)@(x)
            },
        spec::old_or_new::<F>(
            old(table).history(),
            final(table).history(),
            old(table).spec_root(),
            old(table)@,
            final(table)@,
        ),
        old(table).synced() ==> final(table).synced(),
        old(table).synced() ==> disciplined::<F>(
            final(table).history(),
            old(table).history().len() - 1,
            old(table).spec_root(),
            old(table).spec_levels() as nat,
            old(table).spec_max_leaf() as nat,
            old(table).spec_max_phys(),
        ),
        old(table).synced() ==> shrinking(final(table).history(), old(table).history().len() - 1),
{
    let gpa = gfn * 0x1000;
    let ghost after = |x: u64|
        if spec::large_base(spec::gfn(x)) == gfn {
            Some(Leaf { addr: old(table)@(x)->0.addr, level: 1, attrs: a })
        } else {
            old(table)@(x)
        };
    proof {
        if table.synced() {
            table.lemma_disciplined_start();
        }
    }
    let mut j: u64 = 0;
    while j < 512
        invariant
            table.wf(),
            table.same_shape(old(table)),
            table.frames() == old(table).frames(),
            table.pruned(),
            table.spec_levels() == 4,
            old(table).wf(),
            old(table).synced() ==> table.synced(),
            old(table).synced() ==> disciplined::<F>(
                table.history(),
                old(table).history().len() - 1,
                old(table).spec_root(),
                old(table).spec_levels() as nat,
                old(table).spec_max_leaf() as nat,
                old(table).spec_max_phys(),
            ),
            old(table).synced() ==> shrinking(table.history(), old(table).history().len() - 1),
            gfn % 512 == 0,
            gfn + 512 <= MAX_GFN,
            gpa == gfn * 0x1000,
            j <= 512,
            F::attrs_wf(a),
            forall|x: u64|
                x < GPA_END && spec::large_base(spec::gfn(x)) == gfn ==> #[trigger] old(table)@(
                    x,
                ) is Some && old(table)@(x)->0.level == 1,
            forall|x: u64|
                x < GPA_END ==> #[trigger] table@(x) == if spec::large_base(spec::gfn(x)) == gfn
                    && spec::gfn(x) % 512 < j {
                    Some(Leaf { addr: old(table)@(x)->0.addr, level: 1, attrs: a })
                } else {
                    old(table)@(x)
                },
            forall|x: u64| #[trigger]
                after(x) == if spec::large_base(spec::gfn(x)) == gfn {
                    Some(Leaf { addr: old(table)@(x)->0.addr, level: 1, attrs: a })
                } else {
                    old(table)@(x)
                },
            spec::old_or_new::<F>(
                old(table).history(),
                table.history(),
                old(table).spec_root(),
                old(table)@,
                after,
            ),
        decreases 512 - j,
    {
        let v = gpa + j * 0x1000;
        proof {
            proofs::lemma_gpa((gfn + j) as u64);
            proofs::lemma_large_base((gfn + j) as nat, gfn as nat);
        }
        let ghost before = table.history();
        table.protect(v, 1, a);
        proof {
            if old(table).synced() {
                hv_paging::table::proofs::lemma_disciplined_concat::<F>(
                    before,
                    old(table).history().len() - 1,
                    table.history(),
                    old(table).spec_root(),
                    old(table).spec_levels() as nat,
                    old(table).spec_max_leaf() as nat,
                    old(table).spec_max_phys(),
                );
                hv_paging::table::proofs::lemma_shrinking_concat(
                    before,
                    old(table).history().len() - 1,
                    table.history(),
                );
            }
            assert forall|x: u64| x < GPA_END implies #[trigger] table@(x) == if spec::large_base(
                spec::gfn(x),
            ) == gfn && spec::gfn(x) % 512 < j + 1 {
                Some(Leaf { addr: old(table)@(x)->0.addr, level: 1, attrs: a })
            } else {
                old(table)@(x)
            } by {
                proofs::lemma_same_gfn(x, (gfn + j) as u64);
                proofs::lemma_large_base(spec::gfn(x), gfn as nat);
                if spec::gfn(x) == gfn + j {
                    old(table).lemma_same_leaf(v, x);
                }
            }
            assert forall|k: int, x: u64|
                old(table).history().len() <= k < table.history().len() && x
                    < GPA_END implies #[trigger] walk::<F>(
                table.history()[k],
                old(table).spec_root(),
                4,
                x,
            ) == old(table)@(x) || walk::<F>(table.history()[k], old(table).spec_root(), 4, x)
                == after(x) by {
                if k == before.len() {
                    assert(table@(x) == walk::<F>(
                        table.history()[k],
                        old(table).spec_root(),
                        4,
                        x,
                    ));
                }
            }
        }
        j += 1;
    }
    proof {
        assert forall|k: int, x: u64|
            old(table).history().len() <= k < table.history().len() && x
                < GPA_END implies #[trigger] walk::<F>(
            table.history()[k],
            old(table).spec_root(),
            4,
            x,
        ) == old(table)@(x) || walk::<F>(table.history()[k], old(table).spec_root(), 4, x)
            == table@(x) by {
            assert(after(x) == table@(x));
        }
    }
}

impl<F: Nested, M: TableMem> Child<F, M> {
    /// An empty address space in `mem`, which holds no table, with its root table from `alloc`.
    /// Its tables and the frames that it maps lie below 2^`maxphyaddr`. `guest_pat` says whether
    /// the child's PAT applies: whether the processor self-snoops, in a format that can override
    /// the child's PAT (EPT); in one that can't (NPT), it always applies. `large_leaves` says
    /// whether a large page may be one 2 MiB leaf: whether every processor that runs the child
    /// supports 2 MiB pages in the format (EPT: bit 16 of IA32_VMX_EPT_VPID_CAP), without which it
    /// would find the tables misconfigured, and isn't affected by iTLB multihit (Intel: it
    /// enumerates PSCHANGE_MC_NO), so that none machine-checks when a translation's page size
    /// changes. Otherwise a large page is a table of 512 4 KiB leaves.
    pub fn new<A: FrameAlloc>(
        mem: M,
        alloc: &mut A,
        maxphyaddr: u64,
        guest_pat: bool,
        large_leaves: bool,
    ) -> (r: Result<Self, NoMemory>)
        requires
            mem.inv(),
            mem.contents().dom() =~= Set::<u64>::empty(),
            old(alloc).inv(),
            36 <= maxphyaddr <= 52,
            guest_pat || F::overrides_pat(),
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
                let c = Child {
                    table,
                    guest_pat,
                    large_leaves,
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

    /// The physical address of the root table, which the EPT pointer names, below the bound below
    /// which the tables lie.
    pub fn root(&self) -> (root: u64)
        ensures
            root == self.spec_root(),
            self.wf() ==> root < self.spec_max_phys(),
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
            self.lemma_page_of(gfn as nat);
        }
        let leaf = self.table.lookup(gpa)?;
        let rights = F::rights_of(leaf.attrs);
        if leaf.level == 2 {
            Some((leaf.addr / 0x1000 + gfn % 512, rights))
        } else {
            Some((leaf.addr / 0x1000, rights))
        }
    }

    /// Maps guest frame `gfn`, which isn't mapped, to host frame `frame` with `rights`, which
    /// include read. The tables that it adds come from `alloc`, which it takes them all from
    /// before it links any. It fails with `NoMemory`, and changes nothing, if `alloc` runs out,
    /// or if `frame` lies at or above 2^MAXPHYADDR, where the tables can't reach it.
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
            r is Err ==> final(self).tables() == old(self).tables() && final(alloc).used() == old(
                alloc,
            ).used(),
            final(self).large() == old(self).large(),
            frame >= old(self).max_frame() ==> r is Err,
            old(self).tables() <= final(self).tables(),
            spec::old_or_new::<F>(
                old(self).history(),
                final(self).history(),
                old(self).spec_root(),
                old(self).leaves(),
                final(self).leaves(),
            ),
            spec::old_or_new_pages(
                old(self).memories(),
                final(self).memories(),
                old(self).view(),
                final(self).view(),
            ),
            final(self).steps_from(old(self)),
            growing(final(self).history(), old(self).history().len() - 1),
    {
        if frame >= self.table.max_phys() / 0x1000 {
            proof {
                self.table.lemma_disciplined_start();
            }
            return Err(NoMemory);
        }
        let gpa = gfn * 0x1000;
        let a = attrs::<F>(rights, self.guest_pat, false);
        proof {
            proofs::lemma_gpa(gfn);
        }
        let ghost pre = *self;
        if self.table.map(alloc, gpa, 1, frame * 0x1000, a).is_err() {
            return Err(NoMemory);
        }
        self.pages = Ghost(self.pages@.insert(gfn as nat, Page { frame: frame as nat, rights }));
        proof {
            assert forall|x: u64| x < GPA_END implies #[trigger] self.table@(x) == spec::leaf::<F>(
                self.pages@,
                self.large@,
                self.large_leaves,
                self.guest_pat,
                x,
            ) by {
                proofs::lemma_same_gfn(x, gfn);
            }
            proofs::lemma_walk_steps(pre.table, self.table);
            self.lemma_old_or_new(&pre);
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
            r is None ==> final(self).tables() == old(self).tables(),
            spec::old_or_new::<F>(
                old(self).history(),
                final(self).history(),
                old(self).spec_root(),
                old(self).leaves(),
                final(self).leaves(),
            ),
            spec::old_or_new_pages(
                old(self).memories(),
                final(self).memories(),
                old(self).view(),
                final(self).view(),
            ),
            final(self).steps_from(old(self)),
            shrinking(final(self).history(), old(self).history().len() - 1),
    {
        proof {
            self.table.lemma_disciplined_start();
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
        let ghost pre = *self;
        self.table.unmap(gpa, 1);
        let ghost mid = self.table;
        self.table.prune(alloc, gpa);
        self.pages = Ghost(self.pages@.remove(gfn as nat));
        proof {
            hv_paging::table::proofs::lemma_disciplined_concat::<F>(
                mid.history(),
                pre.table.history().len() - 1,
                self.table.history(),
                pre.table.spec_root(),
                4,
                2,
                pre.table.spec_max_phys(),
            );
            hv_paging::table::proofs::lemma_shrinking_concat(
                mid.history(),
                pre.table.history().len() - 1,
                self.table.history(),
            );
            assert forall|x: u64| x < GPA_END implies #[trigger] self.table@(x) == spec::leaf::<F>(
                self.pages@,
                self.large@,
                self.large_leaves,
                self.guest_pat,
                x,
            ) by {
                proofs::lemma_same_gfn(x, gfn);
            }
            proofs::lemma_one_write(pre.table, mid);
            proofs::lemma_then_prune(pre.table, mid, self.table);
            self.lemma_old_or_new(&pre);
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
            spec::old_or_new::<F>(
                old(self).history(),
                final(self).history(),
                old(self).spec_root(),
                old(self).leaves(),
                final(self).leaves(),
            ),
            spec::old_or_new_pages(
                old(self).memories(),
                final(self).memories(),
                old(self).view(),
                final(self).view(),
            ),
            final(self).steps_from(old(self)),
            shrinking(final(self).history(), old(self).history().len() - 1),
    {
        let gpa = gfn * 0x1000;
        let a = attrs::<F>(rights, self.guest_pat, false);
        proof {
            proofs::lemma_gpa(gfn);
        }
        let ghost pre = *self;
        self.table.protect(gpa, 1, a);
        self.pages = Ghost(
            self.pages@.insert(gfn as nat, Page { frame: self.pages@[gfn as nat].frame, rights }),
        );
        proof {
            assert forall|x: u64| x < GPA_END implies #[trigger] self.table@(x) == spec::leaf::<F>(
                self.pages@,
                self.large@,
                self.large_leaves,
                self.guest_pat,
                x,
            ) by {
                proofs::lemma_same_gfn(x, gfn);
            }
            proofs::lemma_one_write(pre.table, self.table);
            self.lemma_old_or_new(&pre);
        }
    }

    /// Maps the 512 guest frames from `gfn`, none of which is mapped, to the 512 host frames from
    /// `frame`, with `rights`, which include read, as one large page: `gfn` and `frame` are
    /// multiples of 512. The tables that it adds come from `alloc`, the one that holds the large
    /// page's 4 KiB leaves included, which it takes them all from before it links any. It fails
    /// with `NoMemory`, and changes nothing, if `alloc` runs out, or if the host frames reach
    /// 2^MAXPHYADDR, where the tables can't reach them.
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
            r is Err ==> final(self).tables() == old(self).tables() && final(alloc).used() == old(
                alloc,
            ).used(),
            frame + 512 > old(self).max_frame() ==> r is Err,
            old(self).tables() <= final(self).tables(),
            spec::old_or_new::<F>(
                old(self).history(),
                final(self).history(),
                old(self).spec_root(),
                old(self).leaves(),
                final(self).leaves(),
            ),
            spec::old_or_new_pages(
                old(self).memories(),
                final(self).memories(),
                old(self).view(),
                final(self).view(),
            ),
            final(self).steps_from(old(self)),
            growing(final(self).history(), old(self).history().len() - 1),
    {
        let frames = self.table.max_phys() / 0x1000;
        if frame >= frames || frames - frame < 512 {
            proof {
                self.table.lemma_disciplined_start();
            }
            return Err(NoMemory);
        }
        let gpa = gfn * 0x1000;
        let a = attrs::<F>(rights, self.guest_pat, true);
        proof {
            proofs::lemma_gpa(gfn);
            proofs::lemma_large_frame(frame, self.table.spec_max_phys());
        }
        // No table is in the way, since the guest frames are unmapped and the tables pruned, so
        // the engine fails only when `alloc` runs out; its contract doesn't say so, and either
        // failure is reported as `NoMemory`.
        let ghost pages = self.pages@.union_prefer_right(
            spec::large_pages(gfn as nat, frame as nat, rights),
        );
        let ghost large = self.large@.insert(gfn as nat);
        let ghost pre = *self;
        if self.large_leaves {
            if self.table.map(alloc, gpa, 2, frame * 0x1000, a).is_err() {
                return Err(NoMemory);
            }
        } else {
            if self.table.map_table(alloc, gpa, 2, frame * 0x1000, a).is_err() {
                return Err(NoMemory);
            }
        }
        self.pages = Ghost(pages);
        self.large = Ghost(large);
        proof {
            self.lemma_mapped_large(&pre, gfn, frame, rights);
            proofs::lemma_walk_steps(pre.table, self.table);
            self.lemma_old_or_new(&pre);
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
                    &&& final(self).tables() == old(self).tables()
                },
            },
            spec::old_or_new::<F>(
                old(self).history(),
                final(self).history(),
                old(self).spec_root(),
                old(self).leaves(),
                final(self).leaves(),
            ),
            spec::old_or_new_pages(
                old(self).memories(),
                final(self).memories(),
                old(self).view(),
                final(self).view(),
            ),
            final(self).steps_from(old(self)),
            shrinking(final(self).history(), old(self).history().len() - 1),
    {
        proof {
            self.table.lemma_disciplined_start();
            assert(gfn & 0x1ff == 0 <==> gfn % 512 == 0) by (bit_vector);
        }
        if gfn >= MAX_GFN || gfn & 0x1ff != 0 {
            return None;
        }
        let gpa = gfn * 0x1000;
        proof {
            proofs::lemma_gpa(gfn);
            proofs::lemma_large_base(gfn as nat, gfn as nat);
            self.lemma_page_of(gfn as nat);
        }
        let leaf = self.table.lookup(gpa)?;
        if !F::marked(leaf.attrs) {
            return None;
        }
        let ghost pre = *self;
        if self.large_leaves {
            self.table.unmap(gpa, 2);
            proof {
                assert forall|x: u64| x < GPA_END implies #[trigger] self.table@(x)
                    == if spec::large_base(spec::gfn(x)) == gfn {
                    None
                } else {
                    old(self).table@(x)
                } by {
                    proofs::lemma_same_large(x, gfn);
                }
                proofs::lemma_one_write(pre.table, self.table);
            }
        } else {
            proof {
                assert forall|x: u64|
                    x < GPA_END && spec::large_base(spec::gfn(x))
                        == gfn implies #[trigger] self.table@(x) is Some && self.table@(x)->0.level
                    == 1 by {}
            }
            unmap_leaves(&mut self.table, gfn);
        }
        let ghost mid = self.table;
        self.table.prune(alloc, gpa);
        self.pages = Ghost(self.pages@.remove_keys(spec::large_range(gfn as nat)));
        self.large = Ghost(self.large@.remove(gfn as nat));
        proof {
            hv_paging::table::proofs::lemma_disciplined_concat::<F>(
                mid.history(),
                pre.table.history().len() - 1,
                self.table.history(),
                pre.table.spec_root(),
                4,
                2,
                pre.table.spec_max_phys(),
            );
            hv_paging::table::proofs::lemma_shrinking_concat(
                mid.history(),
                pre.table.history().len() - 1,
                self.table.history(),
            );
            assert forall|g: nat| #[trigger]
                self.large@.contains(spec::large_base(g)) implies self.pages@.contains_key(g)
                && self.pages@[g] == (Page {
                frame: self.pages@[spec::large_base(g)].frame + g % 512,
                rights: self.pages@[spec::large_base(g)].rights,
            }) by {
                proofs::lemma_large_base(g, gfn as nat);
                proofs::lemma_large_base(spec::large_base(g), gfn as nat);
            }
            assert forall|x: u64| x < GPA_END implies #[trigger] self.table@(x) == spec::leaf::<F>(
                self.pages@,
                self.large@,
                self.large_leaves,
                self.guest_pat,
                x,
            ) by {
                proofs::lemma_large_base(spec::gfn(x), gfn as nat);
                proofs::lemma_large_base(spec::large_base(spec::gfn(x)), gfn as nat);
            }
            proofs::lemma_then_prune(pre.table, mid, self.table);
            self.lemma_old_or_new(&pre);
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
            spec::old_or_new::<F>(
                old(self).history(),
                final(self).history(),
                old(self).spec_root(),
                old(self).leaves(),
                final(self).leaves(),
            ),
            spec::old_or_new_pages(
                old(self).memories(),
                final(self).memories(),
                old(self).view(),
                final(self).view(),
            ),
            final(self).steps_from(old(self)),
            shrinking(final(self).history(), old(self).history().len() - 1),
    {
        let gpa = gfn * 0x1000;
        let a = attrs::<F>(rights, self.guest_pat, true);
        proof {
            proofs::lemma_gpa(gfn);
            proofs::lemma_large_base(gfn as nat, gfn as nat);
        }
        let ghost pre = *self;
        if self.large_leaves {
            self.table.protect(gpa, 2, a);
            proof {
                assert forall|x: u64| x < GPA_END implies #[trigger] self.table@(x)
                    == if spec::large_base(spec::gfn(x)) == gfn {
                    Some(Leaf { addr: old(self).table@(gpa)->0.addr, level: 2, attrs: a })
                } else {
                    old(self).table@(x)
                } by {
                    proofs::lemma_same_large(x, gfn);
                }
                proofs::lemma_one_write(pre.table, self.table);
            }
        } else {
            proof {
                assert forall|x: u64|
                    x < GPA_END && spec::large_base(spec::gfn(x))
                        == gfn implies #[trigger] self.table@(x) is Some && self.table@(x)->0.level
                    == 1 by {}
            }
            protect_leaves(&mut self.table, gfn, a);
        }
        let ghost pages = spec::large_pages(gfn as nat, self.pages@[gfn as nat].frame, rights);
        self.pages = Ghost(self.pages@.union_prefer_right(pages));
        proof {
            self.lemma_protected_large(&pre, gfn, rights);
            self.lemma_old_or_new(&pre);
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
            self.lemma_page_of(gfn as nat);
        }
        let leaf = self.table.lookup(gfn * 0x1000)?;
        if F::marked(leaf.attrs) {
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

/// What a child's tables make of the access that a nested page fault (VMX: an EPT violation)
/// reported, as one walk of them found it ([`fault_in`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// A page maps the address and allows the access, so the fault was spurious.
    Allowed,
    /// A page maps the address, but its rights deny the access.
    Denied,
    /// No page maps the address.
    Unmapped,
}

/// What a walk that takes no lock loaded, for the proofs: one entry per level, from level 4 down,
/// each with the table that holds it (`spec::given`).
pub type Loads = Ghost<Seq<(u64, u64)>>;

/// What the child's tables, of format `F`, whose root table is at `root`, make of an access to
/// `gpa` that needs every right in `access`: whether the page that the walk of `gpa` ends in allows
/// the access or denies it, or the walk ends without a page. The child's VP asks, while other
/// processors change the tables, whether a nested page fault is spurious, and if it isn't, whether
/// it hit a page. The answer comes from one walk ([`lookup_in`]), so it's what the tables said at
/// one moment during that walk: two walks could each find another state, such as no page and then
/// the page that a map added in between. Also gives, for the proofs, what that walk loaded. Where a
/// child's own tables hold it, the answer is what its address space makes of the access
/// (`Child::lemma_fault_in`).
pub fn fault_in<F: Nested, L: Load>(mem: &L, root: u64, gpa: u64, access: Rights) -> (r: (
    Fault,
    Loads,
))
    ensures
        spec::given(mem, gpa, r.1@),
        spec::chained::<F>(root, r.1@),
        forall|m: Map<u64, Seq<u64>>| #[trigger]
            spec::holds(m, gpa, r.1@) ==> r.0 == spec::fault::<F>(
                spec::page_at::<F>(m, root, gpa),
                access,
            ),
{
    let (page, loads) = lookup_in::<F, L>(mem, root, gpa);
    let fault = match page {
        Some((_, attrs)) => {
            let rights = F::rights_of(attrs);
            if (rights.read || !access.read) && (rights.write || !access.write) && (rights.execute
                || !access.execute) {
                Fault::Allowed
            } else {
                Fault::Denied
            }
        },
        None => Fault::Unmapped,
    };
    (fault, loads)
}

/// Where the child's tables, of format `F`, whose root table is at `root`, translate `gpa`: the
/// address that `gpa` maps to in the page that the walk of `gpa` ends in, and the page's
/// attributes, or `None` if the walk ends without a page. It loads one entry per level from `mem`
/// and takes no lock, for readers that run while other processors change the tables: the child's
/// VP that tells what a nested page fault hit ([`fault_in`]), and a reader that needs the frame
/// and its memory type, such as one that reads a guest's bytes through hv's direct map.
///
/// It also gives, for the proofs, what it loaded (`spec::given`), from `root` on down
/// (`spec::chained`). In any tables that hold all of that (`spec::holds`), the format's walk of
/// `gpa` from `root` finds what the answer says. Where a child's own tables do, the answer is what
/// its address space translates `gpa` to (`Child::lemma_lookup_in`).
///
/// Other processors may change the tables between two loads. That the tables still held the whole
/// record at one moment during the walk, so that the answer is what they said then, isn't proved.
/// It holds because:
/// - only hv writes these entries, each change in one store: EPT's accessed and dirty flags are off,
///   and NPT's are preset ([`hv_paging::nested::Nested`]);
/// - a table is linked once it's cleared or filled, and unlinked only once it's empty, or never, if
///   it's one of the root's;
/// - the caller keeps the pool from handing out an unlinked table again before the walk ends
///   ([`hv_paging::mem::DirectMem::loads`]), so nothing writes it meanwhile.
///
/// So a page that the walk finds is in the tables at its last load: the table that holds it isn't
/// empty, so it's still linked, and so are the tables that link to it. A walk that finds no page
/// reads that from a table that's linked at its last load, or from one that an unmap emptied and
/// unlinked after the walk loaded the link to it, and the tables said no page right before that
/// unlink.
pub fn lookup_in<F: Nested, L: Load>(mem: &L, root: u64, gpa: u64) -> (r: (
    Option<(u64, F::Attrs)>,
    Loads,
))
    ensures
        spec::given(mem, gpa, r.1@),
        spec::chained::<F>(root, r.1@),
        forall|m: Map<u64, Seq<u64>>| #[trigger]
            spec::holds(m, gpa, r.1@) ==> spec::found(spec::page_at::<F>(m, root, gpa), gpa, r.0),
{
    let ghost mut loads: Seq<(u64, u64)> = Seq::empty();
    if gpa >= GPA_END {
        return (None, Ghost(loads));
    }
    let mut table = root;
    let mut level: u64 = 4;
    loop
        invariant
            1 <= level <= 4,
            gpa < GPA_END,
            loads.len() == 4 - level,
            spec::given(mem, gpa, loads),
            spec::chained::<F>(root, loads),
            level == 4 ==> table == root,
            level < 4 ==> spec::references::<F>(loads.last().1, (level + 1) as nat, table),
            forall|m: Map<u64, Seq<u64>>| #[trigger]
                spec::holds(m, gpa, loads) ==> walk::<F>(m, root, 4, gpa) == walk::<F>(
                    m,
                    table,
                    level as nat,
                    gpa,
                ),
        decreases level,
    {
        let entry = mem.load(table, index(gpa, level));
        proof {
            proofs::lemma_given_push(mem, gpa, loads, table, entry);
            proofs::lemma_chained_push::<F>(root, loads, table, entry);
            loads = loads.push((table, entry));
        }
        match F::decode(entry, level) {
            Entry::Page { addr, attrs } => {
                let offset: u64 = if level == 1 {
                    0xfff
                } else if level == 2 {
                    0x1f_ffff
                } else if level == 3 {
                    0x3fff_ffff
                } else {
                    0x7f_ffff_ffff
                };
                proof {
                    proofs::lemma_in_page(addr, gpa);
                }
                return (Some((addr | (gpa & offset), attrs)), Ghost(loads));
            },
            Entry::Absent => return (None, Ghost(loads)),
            Entry::Table { addr } => {
                if level == 1 {
                    proof {
                        assert forall|m: Map<u64, Seq<u64>>| #[trigger]
                            spec::holds(m, gpa, loads) implies spec::page_at::<F>(
                            m,
                            root,
                            gpa,
                        ) is None by {
                            assert(walk::<F>(m, addr, 0, gpa) is None);
                        }
                    }
                    return (None, Ghost(loads));
                }
                table = addr;
                level -= 1;
            },
        }
    }
}

} // verus!
