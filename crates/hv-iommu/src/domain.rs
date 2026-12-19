// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's identity domain (docs/PLAN.md §4.2, §4.5): the I/O page tables that every device
//! of the root uses on every unit. They map each frame that the root may reach to itself, for
//! reading and writing, and nothing else, so DMA never reaches hv's frames. hv builds them on
//! hv-paging's engine, generic over the IOMMU's table format `F`: VT-d's second-stage format, or
//! AMD-Vi's I/O page table format (M8). Each has its own `impl` block with its links to
//! hv-hwspec's walk: VT-d's here, with its context tables, and AMD-Vi's in `amdvi`.

use crate::amdvi::io_table::AmdIo;
use crate::second_stage::{Rights, SecondStage};
use crate::tables::{OutOfMemory, Tables};
use hv_paging::format::Format;
use hv_paging::mem::{ContiguousAlloc, FrameAlloc, TableMem};
use hv_paging::table::PageTable;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::second_stage::proofs::{lemma_reaches, lemma_walk};
#[cfg(verus_only)]
use hv_hwspec::addr::{Perms, PhysMem};
#[cfg(verus_only)]
use hv_hwspec::iotlb::{SsCached, ss_walk_reaches};
#[cfg(verus_only)]
use hv_hwspec::vtd::{VtdCaps, ss_walk_from};
#[cfg(verus_only)]
use hv_paging::mem::run;
#[cfg(verus_only)]
use hv_paging::table::proofs::lemma_walk_leaf;
#[cfg(verus_only)]
use hv_paging::table::spec::{agrees, keeps_tables, low, same_page, steps};

#[cfg(verus_keep_ghost)]
mod amdvi;
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// A table format that the identity domain can use: its pages carry `Rights`, and it can encode a
/// page that DMA may read and write. Like hv-paging's `Nested`, it carries the format's facts that
/// the generic code needs.
pub trait IdentityFormat: Format<Attrs = Rights> {
    proof fn lemma_rw()
        ensures
            Self::attrs_wf(spec::rw()),
    ;
}

impl IdentityFormat for SecondStage {
    proof fn lemma_rw() {
    }
}

impl IdentityFormat for AmdIo {
    proof fn lemma_rw() {
    }
}

/// The identity domain's tables, in format `F`, in `table`, with frames for them from `alloc`, and
/// the frames that deposits hid from it. The domain never merges pages: `hide` splits a page down
/// to 4 KiB, and `reveal` maps the 4-KiB page again in the slot that hiding left. M8's AMD-Vi
/// instance relies on that, so adding a merge needs its own review.
pub struct Domain<F: IdentityFormat, M: TableMem, A: FrameAlloc> {
    table: PageTable<F, M>,
    alloc: A,
    // Only ghost code reads the hidden frames, and plain builds erase them.
    #[allow(dead_code)]
    hidden: Ghost<Set<nat>>,
}

/// The rights of every page of the domain.
fn rw() -> (r: Rights)
    ensures
        r == spec::rw(),
{
    Rights { read: true, write: true }
}

impl<F: IdentityFormat, M: TableMem, A: FrameAlloc> Domain<F, M, A> {
    /// The tables are well formed, with 4 levels, frames from the allocator, and a history that
    /// ends with their memory, and every page that they map translates its addresses to
    /// themselves, readably and writably. Every frame that they map, or that they hid, lies below
    /// `max_phys`, and the tables reach a hidden frame's absent entry, its slot, so that revealing
    /// it needs no table.
    pub closed spec fn wf(&self) -> bool {
        &&& self.table.wf()
        &&& self.table.synced()
        &&& self.table.spec_levels() == 4
        &&& 1 <= self.table.spec_max_leaf() <= 3
        &&& self.table.spec_max_phys() <= 0x1_0000_0000_0000
        &&& self.alloc.inv()
        &&& self.table.frames() <= self.alloc.used()
        &&& forall|v: u64| #[trigger] spec::identity(self.table@(v), v)
        &&& forall|f: nat| #[trigger]
            self.mapped().contains(f) ==> (f + 1) * 0x1000 <= self.spec_max_phys()
        &&& forall|f: nat| #[trigger]
            self.hidden@.contains(f) ==> {
                &&& f < spec::FRAMES
                &&& (f + 1) * 0x1000 <= self.spec_max_phys()
                &&& !self.mapped().contains(f)
                &&& self.table.slot(spec::frame_addr(f), 1)
            }
    }

    /// The frames that the domain maps, each to itself.
    pub closed spec fn mapped(&self) -> Set<nat> {
        Set::<nat>::range(0, spec::FRAMES).filter(|f: nat| self.table@(spec::frame_addr(f)) is Some)
    }

    /// The frames that the domain hid, which it can reveal without memory.
    pub closed spec fn hidden(&self) -> Set<nat> {
        self.hidden@
    }

    pub closed spec fn spec_root(&self) -> u64 {
        self.table.spec_root()
    }

    pub closed spec fn spec_max_leaf(&self) -> u64 {
        self.table.spec_max_leaf()
    }

    pub closed spec fn spec_max_phys(&self) -> u64 {
        self.table.spec_max_phys()
    }

    /// The memory of the tables.
    pub closed spec fn contents(&self) -> Map<u64, Seq<u64>> {
        self.table.contents()
    }

    /// The frames that the allocator handed out and that haven't come back.
    pub closed spec fn used(&self) -> Set<u64> {
        self.alloc.used()
    }

    /// The frames that the allocator handed out for something other than the domain's tables:
    /// hv's root and context tables, for one. The domain never takes them for its tables.
    pub open spec fn others(&self) -> Set<u64> {
        self.used().difference(self.contents().dom())
    }

    /// What the memory of the tables held after each change so far, in order.
    pub closed spec fn history(&self) -> Seq<Map<u64, Seq<u64>>> {
        self.table.history()
    }

    /// `new` has the same root and keeps every entry of the tables that references a table, on
    /// every walk: a unit's walk reaches in `new` the paging-structure entries that it reaches
    /// here.
    pub open spec fn kept_by(&self, new: &Self) -> bool {
        &&& new.spec_root() == self.spec_root()
        &&& forall|va: u64| #[trigger]
            keeps_tables::<F>(self.contents(), new.contents(), self.spec_root(), 4, va)
    }

    /// An empty domain whose tables live in `mem`, which holds no frame yet, with frames from
    /// `alloc` below `max_phys`, and pages of up to `max_leaf` levels: 1 GiB pages at 3, 2 MiB
    /// pages at 2, and 4 KiB pages only at 1.
    pub fn new(mem: M, alloc: A, max_leaf: u64, max_phys: u64) -> (r: Result<Self, OutOfMemory>)
        requires
            mem.inv(),
            mem.contents().dom() == Set::<u64>::empty(),
            alloc.inv(),
            1 <= max_leaf <= 3,
            max_phys <= 0x1_0000_0000_0000,
        ensures
            r matches Ok(d) ==> {
                &&& d.wf()
                &&& d.mapped() == Set::<nat>::empty()
                &&& d.hidden() == Set::<nat>::empty()
                &&& d.spec_max_leaf() == max_leaf
                &&& d.spec_max_phys() == max_phys
            },
    {
        let mut alloc = alloc;
        match PageTable::new(mem, &mut alloc, 4, max_leaf, max_phys) {
            Ok(table) => {
                let d = Domain { table, alloc, hidden: Ghost(Set::empty()) };
                proof {
                    assert(d.mapped() =~= Set::<nat>::empty());
                }
                Ok(d)
            },
            Err(_) => Err(OutOfMemory),
        }
    }

    /// The root of the tables, for the context entries: a 4-KByte-aligned frame below
    /// `max_phys`, if the domain is well formed.
    pub fn root(&self) -> (root: u64)
        ensures
            root == self.spec_root(),
            self.wf() ==> root & 0xfff == 0 && root < self.spec_max_phys(),
    {
        let root = self.table.root();
        proof {
            if self.wf() {
                self.table.lemma_walk_wf(0);
                assert(root & 0xfff == 0) by (bit_vector)
                    requires
                        root % 0x1000 == 0,
                ;
            }
        }
        root
    }

    /// The levels of the domain's largest pages.
    pub fn max_leaf(&self) -> (max_leaf: u64)
        ensures
            max_leaf == self.spec_max_leaf(),
    {
        self.table.max_leaf()
    }

    /// The bound on the addresses of the domain's tables and pages.
    pub fn max_phys(&self) -> (max_phys: u64)
        ensures
            max_phys == self.spec_max_phys(),
    {
        self.table.max_phys()
    }

    /// The root is a 4-KByte-aligned frame below `max_phys`, which is at most 2^48.
    pub proof fn lemma_root(&self)
        requires
            self.wf(),
        ensures
            self.spec_root() % 0x1000 == 0,
            self.spec_root() < self.spec_max_phys(),
            self.spec_max_phys() <= 0x1_0000_0000_0000,
    {
        self.table.lemma_walk_wf(0);
    }

    /// The tables' frames are 4-KByte aligned, below `max_phys`, and the allocator handed them
    /// out.
    pub proof fn lemma_frames(&self)
        requires
            self.wf(),
        ensures
            self.contents().dom() <= self.used(),
            forall|t: u64| #[trigger]
                self.contents().contains_key(t) ==> t % 0x1000 == 0 && t < self.spec_max_phys(),
    {
        self.table.lemma_frames();
        self.table.lemma_frames_ok();
        assert forall|t: u64| #[trigger] self.contents().contains_key(t) implies t % 0x1000 == 0
            && t < self.spec_max_phys() by {
            assert(self.table.frames().contains(t));
        }
    }

    /// The domain keeps its own tables.
    pub proof fn lemma_kept_self(&self)
        requires
            self.wf(),
        ensures
            self.kept_by(self),
    {
        self.lemma_held(self.contents());
    }

    /// Maps the `pages` frames from frame `start` on, at least one, which it doesn't map yet,
    /// each to itself, with 1 GiB and 2 MiB pages where their alignment allows. It builds the
    /// domain, before any frame is hidden. If it runs out of frames for tables, it may have
    /// mapped some of them, and the domain is unusable.
    pub fn map(&mut self, start: u64, pages: u64) -> (r: Result<(), OutOfMemory>)
        requires
            old(self).wf(),
            old(self).hidden() == Set::<nat>::empty(),
            1 <= pages,
            (start + pages) * 0x1000 <= old(self).spec_max_phys(),
            forall|f: nat| start <= f < start + pages ==> !old(self).mapped().contains(f),
        ensures
            final(self).spec_root() == old(self).spec_root(),
            final(self).spec_max_leaf() == old(self).spec_max_leaf(),
            final(self).spec_max_phys() == old(self).spec_max_phys(),
            final(self).hidden() == old(self).hidden(),
            final(self).others() == old(self).others(),
            r is Ok ==> final(self).wf(),
            r is Ok ==> final(self).mapped() == old(self).mapped() + spec::frames(
                start as nat,
                pages as nat,
            ),
    {
        let va = start * 0x1000;
        let ghost pre = self.table@;
        proof {
            assert(low(va) == va) by (bit_vector)
                requires
                    va < 0x1_0000_0000_0000u64,
            ;
            assert forall|v: u64|
                low(va) <= #[trigger] low(v) < low(va) + pages * 0x1000 implies pre(v) is None by {
                proofs::lemma_frame_of(v);
                let f = low(v) / 0x1000;
                proofs::lemma_walk_page::<F>(
                    self.table.contents(),
                    self.table.spec_root(),
                    4,
                    v,
                    spec::frame_addr(f),
                    1,
                );
                assert(start <= f < start + pages) by (nonlinear_arith)
                    requires
                        f == low(v) / 0x1000,
                        start * 0x1000 <= low(v) < (start + pages) * 0x1000,
                ;
                assert(!self.mapped().contains(f));
            }
        }
        proof {
            F::lemma_rw();
        }
        let r = self.table.map_range(&mut self.alloc, va, va, pages, rw());
        proof {
            old(self).table.lemma_frames();
            self.table.lemma_frames();
        }
        if r.is_err() {
            return Err(OutOfMemory);
        }
        proof {
            assert forall|v: u64| #[trigger] spec::identity(self.table@(v), v) by {
                if !(low(va) <= low(v) < low(va) + pages * 0x1000) {
                    assert(spec::identity(old(self).table@(v), v));
                }
            }
            assert forall|f: nat| #[trigger]
                self.mapped().contains(f) == (old(self).mapped() + spec::frames(
                    start as nat,
                    pages as nat,
                )).contains(f) by {
                if f < spec::FRAMES {
                    proofs::lemma_frame_addr(f);
                    let a = spec::frame_addr(f);
                    assert((low(va) <= low(a) < low(va) + pages * 0x1000) == (start <= f < start
                        + pages)) by (nonlinear_arith)
                        requires
                            low(va) == start * 0x1000,
                            low(a) == f * 0x1000,
                    ;
                }
            }
            assert(self.mapped() =~= old(self).mapped() + spec::frames(start as nat, pages as nat));
            assert forall|f: nat| #[trigger] self.mapped().contains(f) implies (f + 1) * 0x1000
                <= self.spec_max_phys() by {
                if !old(self).mapped().contains(f) {
                    assert(start <= f < start + pages);
                }
            }
        }
        Ok(())
    }

    /// Hides frame `frame`, which it maps, from the domain: it splits the page that maps the
    /// frame down to 4 KiB pages, with tables from its allocator, and unmaps the frame's page.
    /// The units may still cache the frame's translation until an invalidation. If it runs out
    /// of tables, it maps and hides what it did before. Either way, it keeps the tables, and
    /// `written` accounts for each of its writes.
    pub fn hide(&mut self, frame: u64) -> (r: Result<(), OutOfMemory>)
        requires
            old(self).wf(),
            old(self).mapped().contains(frame as nat),
        ensures
            final(self).wf(),
            old(self).kept_by(final(self)),
            final(self).spec_max_leaf() == old(self).spec_max_leaf(),
            final(self).spec_max_phys() == old(self).spec_max_phys(),
            final(self).others() == old(self).others(),
            r is Ok ==> {
                &&& final(self).mapped() == old(self).mapped().remove(frame as nat)
                &&& final(self).hidden() == old(self).hidden().insert(frame as nat)
            },
            r is Err ==> {
                &&& final(self).mapped() == old(self).mapped()
                &&& final(self).hidden() == old(self).hidden()
            },
            old(self).written(final(self)),
    {
        let va = frame * 0x1000;
        proof {
            proofs::lemma_frame_addr(frame as nat);
            assert(self.table@(va) is Some);
        }
        let level = match self.table.lookup(va) {
            Some(leaf) => leaf.level,
            None => return Err(OutOfMemory),
        };
        proof {
            self.table.lemma_walk_wf(va);
            lemma_walk_leaf::<F>(
                self.table.contents(),
                self.table.spec_root(),
                4,
                va,
                self.table.spec_max_leaf() as nat,
                self.table.spec_max_phys(),
            );
        }
        if level == 3 {
            let split = self.split(va, 3);
            if split.is_err() {
                return Err(OutOfMemory);
            }
        }
        let ghost mid = *self;
        proof {
            if level != 3 {
                old(self).lemma_written_same(&mid);
            }
        }
        if level >= 2 {
            let split = self.split(va, 2);
            proof {
                let now = *self;
                if level == 3 {
                    old(self).lemma_kept_trans(&mid, &now);
                }
                old(self).lemma_written_trans(&mid, &now);
            }
            if split.is_err() {
                return Err(OutOfMemory);
            }
        }
        let ghost pre = *self;
        self.table.unmap(va, 1);
        self.hidden = Ghost(self.hidden@.insert(frame as nat));
        proof {
            let now = *self;
            pre.table.lemma_frames();
            now.table.lemma_frames();
            assert(now.others() == pre.others());
            if level >= 2 {
                old(self).lemma_kept_trans(&pre, &now);
            }
            assert forall|f: nat| #[trigger]
                self.mapped().contains(f) == pre.mapped().remove(frame as nat).contains(f) by {
                if f < spec::FRAMES && f != frame {
                    proofs::lemma_distinct(f, frame as nat);
                }
            }
            assert(self.mapped() =~= pre.mapped().remove(frame as nat));
            assert forall|f: nat| #[trigger] self.hidden@.contains(f) implies {
                &&& f < spec::FRAMES
                &&& (f + 1) * 0x1000 <= self.spec_max_phys()
                &&& !self.mapped().contains(f)
                &&& self.table.slot(spec::frame_addr(f), 1)
            } by {
                if f != frame {
                    assert(pre.hidden@.contains(f));
                }
            }
            assert(steps(pre.history(), now.history(), pre.contents(), now.contents())) by {
                assert(now.history().subrange(0, pre.history().len() as int) =~= pre.history());
            }
            pre.lemma_written_steps(&now);
            old(self).lemma_written_trans(&pre, &now);
        }
        Ok(())
    }

    /// Splits the page at `level`, 2 or 3, that maps `va` into pages one level down, which keep
    /// its translations, and so the domain's view. It keeps the tables, and `written` accounts
    /// for each of its writes: those that fill the new table, then the one that links it.
    fn split(&mut self, va: u64, level: u64) -> (r: Result<(), OutOfMemory>)
        requires
            old(self).wf(),
            2 <= level <= 3,
            old(self).table@(va) matches Some(leaf) && leaf.level == level,
            va < 0x1_0000_0000_0000,
        ensures
            final(self).wf(),
            old(self).kept_by(final(self)),
            final(self).spec_max_leaf() == old(self).spec_max_leaf(),
            final(self).spec_max_phys() == old(self).spec_max_phys(),
            final(self).mapped() == old(self).mapped(),
            final(self).hidden() == old(self).hidden(),
            final(self).others() == old(self).others(),
            r is Ok ==> (final(self).table@(va) matches Some(leaf) && leaf.level == level - 1),
            old(self).written(final(self)),
            r is Ok ==> {
                &&& old(self).history().len() < final(self).history().len()
                &&& final(self).history().last() == final(self).contents()
            },
    {
        let ghost pre = self.table@;
        let r = self.table.split(&mut self.alloc, va, level);
        proof {
            old(self).table.lemma_frames();
            self.table.lemma_frames();
            assert(self.others() == old(self).others());
            let leaf = pre(va)->0;
            assert(spec::identity(pre(va), va));
            if r is Ok {
                assert forall|v: u64| #[trigger] spec::identity(self.table@(v), v) by {
                    if same_page(v, va, level as nat, 4) {
                        proofs::lemma_split(leaf.addr, va, v, level as nat);
                    } else {
                        assert(spec::identity(pre(v), v));
                    }
                }
            }
            assert forall|f: nat| #[trigger]
                self.mapped().contains(f) == old(self).mapped().contains(f) by {
                let a = spec::frame_addr(f);
                if r is Ok && f < spec::FRAMES && same_page(a, va, level as nat, 4) {
                    proofs::lemma_walk_page::<F>(
                        old(self).table.contents(),
                        old(self).table.spec_root(),
                        4,
                        a,
                        va,
                        level as nat,
                    );
                }
            }
            assert(self.mapped() =~= old(self).mapped());
            assert forall|f: nat| #[trigger] self.mapped().contains(f) implies (f + 1) * 0x1000
                <= self.spec_max_phys() by {
                assert(old(self).mapped().contains(f));
            }
            let now = *self;
            if r is Ok {
                old(self).lemma_written_steps(&now);
            } else {
                old(self).lemma_written_same(&now);
            }
        }
        match r {
            Ok(()) => Ok(()),
            Err(_) => Err(OutOfMemory),
        }
    }

    /// Reveals frame `frame`, which it hid, mapping it to itself again in the slot that hiding
    /// left, which needs no memory. It keeps the tables, which it changes with one write that
    /// `written` accounts for.
    pub fn reveal(&mut self, frame: u64)
        requires
            old(self).wf(),
            old(self).hidden().contains(frame as nat),
        ensures
            final(self).wf(),
            old(self).kept_by(final(self)),
            final(self).spec_max_leaf() == old(self).spec_max_leaf(),
            final(self).spec_max_phys() == old(self).spec_max_phys(),
            final(self).others() == old(self).others(),
            final(self).mapped() == old(self).mapped().insert(frame as nat),
            final(self).hidden() == old(self).hidden().remove(frame as nat),
            old(self).written(final(self)),
    {
        proof {
            proofs::lemma_frame_addr(frame as nat);
        }
        let va = frame * 0x1000;
        let ghost pre = *self;
        proof {
            F::lemma_rw();
        }
        self.table.remap(va, 1, va, rw());
        self.hidden = Ghost(self.hidden@.remove(frame as nat));
        proof {
            pre.table.lemma_frames();
            self.table.lemma_frames();
            assert(self.others() == pre.others());
            assert forall|v: u64| #[trigger] spec::identity(self.table@(v), v) by {
                if same_page(v, va, 1, 4) {
                    proofs::lemma_page(va, v);
                } else {
                    assert(spec::identity(pre.table@(v), v));
                }
            }
            assert forall|f: nat| #[trigger]
                self.mapped().contains(f) == pre.mapped().insert(frame as nat).contains(f) by {
                if f < spec::FRAMES && f != frame {
                    proofs::lemma_distinct(f, frame as nat);
                }
            }
            assert(self.mapped() =~= pre.mapped().insert(frame as nat));
            assert forall|f: nat| #[trigger] self.hidden@.contains(f) implies {
                &&& f < spec::FRAMES
                &&& (f + 1) * 0x1000 <= self.spec_max_phys()
                &&& !self.mapped().contains(f)
                &&& self.table.slot(spec::frame_addr(f), 1)
            } by {
                assert(pre.hidden@.contains(f));
                proofs::lemma_distinct(f, frame as nat);
            }
            let now = *self;
            assert(steps(pre.history(), now.history(), pre.contents(), now.contents())) by {
                assert(now.history().subrange(0, pre.history().len() as int) =~= pre.history());
            }
            pre.lemma_written_steps(&now);
        }
    }
}

impl<F: IdentityFormat, M: TableMem, A: ContiguousAlloc> Domain<F, M, A> {
    /// Takes `n` contiguous frames from the domain's allocator, at least one, for something other
    /// than its tables that a device reads whole: AMD-Vi's device table (`amdvi::platform::start`).
    /// The allocator then counts them in use, so the domain never takes them for its tables, as
    /// with `context_tables`. The domain doesn't change otherwise.
    pub fn take_run(&mut self, n: u64) -> (r: Result<u64, OutOfMemory>)
        requires
            old(self).wf(),
            1 <= n,
        ensures
            final(self).wf(),
            final(self).mapped() == old(self).mapped(),
            final(self).hidden() == old(self).hidden(),
            final(self).spec_root() == old(self).spec_root(),
            final(self).spec_max_leaf() == old(self).spec_max_leaf(),
            final(self).spec_max_phys() == old(self).spec_max_phys(),
            final(self).contents() == old(self).contents(),
            final(self).history() == old(self).history(),
            r matches Ok(base) ==> {
                &&& base % 0x1000 == 0
                &&& base + n * 0x1000 <= u64::MAX
                &&& final(self).others() == old(self).others().union(run(base, n))
            },
            r is Err ==> final(self).others() == old(self).others(),
    {
        let r = self.alloc.alloc_run(n);
        proof {
            self.table.lemma_frames();
            assert forall|f: nat| #[trigger] self.mapped().contains(f) implies (f + 1) * 0x1000
                <= self.spec_max_phys() by {
                assert(old(self).mapped().contains(f));
            }
            if let Some(base) = r {
                assert(self.others() =~= old(self).others().union(run(base, n)));
            }
        }
        match r {
            Some(base) => Ok(base),
            None => Err(OutOfMemory),
        }
    }
}

impl<M: TableMem, A: FrameAlloc> Domain<SecondStage, M, A> {
    /// Builds hv's root and context tables, which send every requester to the domain, in `mem`,
    /// which holds no frame yet, with frames below `limit` from the domain's allocator: the
    /// allocator then counts them in use, so the domain never takes them for its own tables. The
    /// domain doesn't change otherwise.
    pub fn context_tables(&mut self, mem: M, limit: u64) -> (r: Result<Tables<M>, OutOfMemory>)
        requires
            old(self).wf(),
            mem.inv(),
            mem.contents().dom() == Set::<u64>::empty(),
        ensures
            final(self).wf(),
            final(self).mapped() == old(self).mapped(),
            final(self).hidden() == old(self).hidden(),
            final(self).spec_root() == old(self).spec_root(),
            final(self).spec_max_leaf() == old(self).spec_max_leaf(),
            final(self).spec_max_phys() == old(self).spec_max_phys(),
            final(self).contents() == old(self).contents(),
            final(self).history() == old(self).history(),
            r matches Ok(t) ==> {
                &&& t.wf(limit)
                &&& t.spec_slptp() == old(self).spec_root()
                &&& final(self).others() == old(self).others() + t.frames()
            },
    {
        let slptp = self.root();
        proof {
            self.lemma_root();
            self.table.lemma_frames();
            assert(slptp & 0xfff == 0) by (bit_vector)
                requires
                    slptp % 0x1000 == 0,
            ;
        }
        let r = Tables::new(mem, &mut self.alloc, slptp, limit);
        proof {
            assert forall|f: nat| #[trigger] self.mapped().contains(f) implies (f + 1) * 0x1000
                <= self.spec_max_phys() by {
                assert(old(self).mapped().contains(f));
            }
        }
        match r {
            Ok(t) => {
                proof {
                    assert(self.others() =~= old(self).others() + t.frames());
                }
                Ok(t)
            },
            Err(e) => Err(e),
        }
    }

    /// A unit that reads the tables from physical memory `pm`, with capabilities `caps`, finds
    /// for each address below 2^48 the translation to itself, with read and write permission, if
    /// the domain maps its frame, and none otherwise (§3.7). Its pages are of sizes that the unit
    /// supports, below 2^HAW.
    pub proof fn lemma_hardware(&self, pm: PhysMem, caps: VtdCaps, addr: u64)
        requires
            self.wf(),
            agrees(pm, self.contents()),
            12 <= caps.haw <= 52,
            self.spec_max_phys() <= 1u64 << caps.haw,
            self.spec_max_leaf() >= 2 ==> caps.page_2m,
            self.spec_max_leaf() >= 3 ==> caps.page_1g,
            addr < 0x1_0000_0000_0000,
        ensures
            match ss_walk_from(pm, caps, addr, 4, self.spec_root() | 1, Perms::all()) {
                None => !self.mapped().contains(addr as nat / 0x1000),
                Some(t) => {
                    &&& self.mapped().contains(addr as nat / 0x1000)
                    &&& t.perms == (Perms { read: true, write: true, execute: false })
                    &&& t.page | t.size.offset(addr) == addr
                },
            },
    {
        lemma_walk(&self.table, pm, caps, addr);
        proofs::lemma_frame_of(addr);
        let f = low(addr) / 0x1000;
        assert(low(addr) == addr) by (bit_vector)
            requires
                addr < 0x1_0000_0000_0000u64,
        ;
        proofs::lemma_walk_page::<SecondStage>(
            self.table.contents(),
            self.table.spec_root(),
            4,
            addr,
            spec::frame_addr(f),
            1,
        );
        if let Some(leaf) = self.table@(addr) {
            assert(spec::identity(self.table@(addr), addr));
            self.table.lemma_walk_wf(addr);
            lemma_walk_leaf::<SecondStage>(
                self.table.contents(),
                self.table.spec_root(),
                4,
                addr,
                self.table.spec_max_leaf() as nat,
                self.table.spec_max_phys(),
            );
            proofs::lemma_page_offset(leaf.addr, addr, leaf.level as nat);
        }
    }

    /// A unit's walk of `addr`, from the pointer that a context entry holds, reaches in memory
    /// `pn`, which holds the tables of `new`, every paging-structure entry `c` that it reaches in
    /// memory `pm`, which holds the domain's tables, if `new` keeps them.
    pub proof fn lemma_reaches(
        &self,
        new: &Self,
        pm: PhysMem,
        pn: PhysMem,
        caps: VtdCaps,
        addr: u64,
        c: SsCached,
    )
        requires
            self.wf(),
            self.kept_by(new),
            agrees(pm, self.contents()),
            agrees(pn, new.contents()),
            ss_walk_reaches(pm, caps, addr, 4, self.spec_root() | 1, Perms::all(), c),
        ensures
            ss_walk_reaches(pn, caps, addr, 4, self.spec_root() | 1, Perms::all(), c),
    {
        lemma_reaches(&self.table, new.contents(), pm, pn, caps, addr, c);
    }
}

} // verus!
