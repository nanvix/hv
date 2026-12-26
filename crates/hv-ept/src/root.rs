// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's identity tables (docs/architecture/memory.md), EPT on VMX and NPT on SVM: each frame
//! that the root may reach, at its own address, readable, writable, and executable, with the
//! memory type that the host's physical-type map gives it, and the root's PAT combining with it
//! (EPT: IPAT clear; PLAN §4.3). Beside them, a few aliases, fixed when the tables are built: pages
//! outside the root's frames, each mapped onto another frame outside them, readable only and UC,
//! such as the page of all ones that hides a PCI function's ECAM page (docs/architecture/boot.md,
//! "AMD-Vi first").

use vstd::prelude::*;

use hv_paging::ept::Ept;
use hv_paging::mem::{FrameAlloc, TableMem};
use hv_paging::nested::{MemType, Nested, Rights};
use hv_paging::table::PageTable;

use crate::child::MAX_GFN;
#[cfg(verus_only)]
use crate::child::Page;
#[cfg(verus_only)]
use crate::child::spec::page_of;
#[cfg(verus_only)]
use hv_paging::format::page_size;
#[cfg(verus_only)]
use hv_paging::table::spec::walk;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The end of the guest-physical addresses that 4-level nested paging translates: 256 TiB.
pub const GPA_END: u64 = 0x1_0000_0000_0000;

/// Frames that the root reaches at their own addresses, with the memory type of their mappings,
/// by its code (`MemType::code`): UC (0), WC (1), WT (4), WP (5), or WB (6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Run {
    /// The address of the first frame, 4 KiB aligned.
    pub start: u64,
    /// The number of 4 KiB frames, at least 1.
    pub pages: u64,
    pub memtype: u8,
}

/// A page that the root reaches, outside its frames, as the frame at `target`, readable only and
/// UC: an alias.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Alias {
    /// The page's address, 4 KiB aligned.
    pub page: u64,
    /// The address of the frame that it maps, 4 KiB aligned.
    pub target: u64,
}

/// What the processor supports: the large pages of its nested paging (VMX: IA32_VMX_EPT_VPID_CAP),
/// and MAXPHYADDR.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Caps {
    /// A level-2 entry may map a 2 MiB page (VMX: bit 16).
    pub page_2m: bool,
    /// A level-3 entry may map a 1 GiB page (VMX: bit 17).
    pub page_1g: bool,
    /// MAXPHYADDR (CPUID.80000008H:EAX\[7:0\]).
    pub maxphyaddr: u64,
}

/// The end of the frames that the root's tables map, and that hold them: 2^MAXPHYADDR, but no
/// more than [`GPA_END`].
fn max_phys(caps: Caps) -> (max: u64)
    requires
        spec::caps_ok(caps),
    ensures
        max == spec::max_phys(caps),
        max <= GPA_END,
{
    if caps.maxphyaddr >= 48 {
        GPA_END
    } else {
        let m = caps.maxphyaddr;
        proof {
            assert(1u64 << m <= 0x1_0000_0000_0000u64) by (bit_vector)
                requires
                    m < 48,
            ;
        }
        1u64 << m
    }
}

/// Whether the root's tables can map `r`, below `max`.
fn run_ok(r: &Run, max: u64) -> (ok: bool)
    requires
        max <= GPA_END,
    ensures
        ok == spec::run_ok(*r, max),
{
    proof {
        spec::lemma_aligned(r.start);
    }
    if r.start & 0xfff != 0 || r.pages == 0 || r.pages > 0x10_0000_0000 {
        return false;
    }
    let memtype = r.memtype == 0 || r.memtype == 1 || r.memtype == 4 || r.memtype == 5 || r.memtype
        == 6;
    let size = r.pages * 0x1000;
    memtype && r.start < max && size <= max - r.start
}

/// Whether the root's tables can map `runs` on a processor with `caps`: [`spec::valid`].
pub fn check(runs: &[Run], caps: Caps) -> (ok: bool)
    ensures
        ok == spec::valid(runs@, caps),
{
    if caps.maxphyaddr < 13 || caps.maxphyaddr > 52 {
        return false;
    }
    let max = max_phys(caps);
    let mut k: usize = 0;
    while k < runs.len()
        invariant
            spec::caps_ok(caps),
            max == spec::max_phys(caps),
            max <= GPA_END,
            k <= runs@.len(),
            forall|c: int| 0 <= c < k ==> spec::run_ok(#[trigger] runs@[c], max),
            forall|c: int| 0 < c < k ==> spec::sorted(runs@[c - 1], #[trigger] runs@[c]),
        decreases runs@.len() - k,
    {
        let r = &runs[k];
        if !run_ok(r, max) {
            return false;
        }
        if k > 0 {
            let p = &runs[k - 1];
            if p.start + p.pages * 0x1000 > r.start {
                return false;
            }
        }
        k += 1;
    }
    true
}

/// Whether the root's tables can map alias `a` beside `runs`, below `max`.
fn alias_ok(a: &Alias, runs: &[Run], max: u64) -> (ok: bool)
    requires
        max <= GPA_END,
        forall|k: int| 0 <= k < runs@.len() ==> spec::run_ok(#[trigger] runs@[k], max),
    ensures
        ok == spec::alias_ok(*a, runs@, max),
{
    proof {
        spec::lemma_aligned(a.page);
        spec::lemma_aligned(a.target);
    }
    if a.page & 0xfff != 0 || a.target & 0xfff != 0 || a.page >= max || max - a.page < 0x1000
        || a.target >= max || max - a.target < 0x1000 {
        return false;
    }
    let mut k: usize = 0;
    while k < runs.len()
        invariant
            max <= GPA_END,
            forall|c: int| 0 <= c < runs@.len() ==> spec::run_ok(#[trigger] runs@[c], max),
            k <= runs@.len(),
            forall|c: int|
                0 <= c < k ==> !spec::in_run(#[trigger] runs@[c], a.page) && !spec::in_run(
                    runs@[c],
                    a.target,
                ),
        decreases runs@.len() - k,
    {
        let r = &runs[k];
        proof {
            assert(spec::run_ok(runs@[k as int], max));
        }
        let end = r.start + r.pages * 0x1000;
        if r.start <= a.page && a.page < end || r.start <= a.target && a.target < end {
            return false;
        }
        k += 1;
    }
    true
}

/// Whether the root's tables can map `aliases` beside `runs`, which `check` accepts, on a
/// processor with `caps`: [`spec::aliases_ok`]. What each target is stays the caller's to say: it
/// would accept one of hv's own frames, so hv passes only its page of all ones, which hv-mm's frame
/// table labels reserved, and so the root's tables still map none of hv's frames (T2).
pub fn check_aliases(aliases: &[Alias], runs: &[Run], caps: Caps) -> (ok: bool)
    requires
        spec::valid(runs@, caps),
    ensures
        ok == spec::aliases_ok(aliases@, runs@, caps),
{
    let max = max_phys(caps);
    let mut i: usize = 0;
    while i < aliases.len()
        invariant
            spec::valid(runs@, caps),
            max == spec::max_phys(caps),
            max <= GPA_END,
            i <= aliases@.len(),
            forall|c: int| 0 <= c < i ==> spec::alias_ok(#[trigger] aliases@[c], runs@, max),
            forall|c: int, d: int|
                0 <= c < d < i ==> #[trigger] aliases@[c].page != #[trigger] aliases@[d].page,
        decreases aliases@.len() - i,
    {
        if !alias_ok(&aliases[i], runs, max) || !unseen(aliases, i) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether no alias before the `i`th has its page.
fn unseen(aliases: &[Alias], i: usize) -> (ok: bool)
    requires
        i < aliases@.len(),
    ensures
        ok == forall|c: int| 0 <= c < i ==> #[trigger] aliases@[c].page != aliases@[i as int].page,
{
    let page = aliases[i].page;
    let mut j: usize = 0;
    while j < i
        invariant
            i < aliases@.len(),
            j <= i,
            page == aliases@[i as int].page,
            forall|c: int| 0 <= c < j ==> #[trigger] aliases@[c].page != page,
        decreases i - j,
    {
        if aliases[j].page == page {
            return false;
        }
        j += 1;
    }
    true
}

/// Why `build` or `Root::new` failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// `check` rejects the runs.
    InvalidRuns,
    /// `check_aliases` rejects the aliases.
    InvalidAliases,
    /// The allocator ran out of frames for the tables.
    OutOfMemory,
}

/// The root's identity tables, of format `F`, as deposits and withdrawals change them: the frames
/// of the runs that they were built from, with their memory types, but those that they hid, which
/// the root can't reach, and the aliases that they were built with. A hidden frame keeps the slot
/// that it left in the tables, so it comes back without memory.
pub struct Root<F: Nested, M: TableMem> {
    table: PageTable<F, M>,
    #[allow(dead_code)]
    types: Ghost<IMap<u64, u8>>,
    #[allow(dead_code)]
    hidden: Ghost<Set<u64>>,
    #[allow(dead_code)]
    aliases: Ghost<IMap<u64, u64>>,
}

/// The root's identity tables on VMX: an EPT.
pub type RootEpt<M> = Root<Ept, M>;

/// The attributes of the root's mappings with memory type `memtype`.
fn attrs<F: Nested>(memtype: u8) -> (a: F::Attrs)
    ensures
        a == spec::attrs::<F>(memtype),
        F::attrs_wf(a),
{
    let rights = Rights { read: true, write: true, execute: true };
    let m = match MemType::from_code(memtype) {
        Some(m) => m,
        None => MemType::Uncacheable,
    };
    proof {
        F::lemma_page(rights, m, true, false);
    }
    F::make_page(rights, m, true, false)
}

/// The attributes of the root's aliases.
fn alias_attrs<F: Nested>() -> (a: F::Attrs)
    ensures
        a == spec::alias_attrs::<F>(),
        F::attrs_wf(a),
{
    let rights = Rights { read: true, write: false, execute: false };
    proof {
        F::lemma_page(rights, MemType::Uncacheable, true, false);
    }
    F::make_page(rights, MemType::Uncacheable, true, false)
}

/// Builds the root's identity tables, of format `F`, for `runs` in `mem`, which holds no table,
/// with frames from `alloc`: 4-level tables that map each frame of the runs at its own address,
/// readable, writable, and executable, with the run's memory type and the root's PAT combining
/// with it, and nothing else ([`spec::identity`]). They use 1 GiB and 2 MiB pages wherever `caps`
/// and the runs allow. Their frames come from `alloc`, which held none of them before. If `alloc`
/// runs out of frames, the tables built so far stay allocated: hv builds the root's tables once,
/// at boot, where that failure stops hv.
pub fn build<F: Nested, M: TableMem, A: FrameAlloc>(
    runs: &[Run],
    caps: Caps,
    mem: M,
    alloc: &mut A,
) -> (r: Result<PageTable<F, M>, Error>)
    requires
        mem.inv(),
        mem.contents().dom() =~= Set::<u64>::empty(),
        old(alloc).inv(),
    ensures
        final(alloc).inv(),
        match r {
            Ok(t) => {
                &&& spec::valid(runs@, caps)
                &&& t.wf()
                &&& t.synced()
                &&& t.spec_levels() == 4
                &&& t.spec_max_leaf() == spec::max_leaf(caps)
                &&& t.spec_max_phys() == spec::max_phys(caps)
                &&& spec::identity::<F>(t@, runs@)
                &&& t.frames() <= final(alloc).used()
                &&& final(alloc).used().difference(t.frames()) == old(alloc).used()
            },
            Err(Error::InvalidRuns) => !spec::valid(runs@, caps),
            Err(Error::InvalidAliases) => false,
            Err(Error::OutOfMemory) => spec::valid(runs@, caps),
        },
{
    if !check(runs, caps) {
        return Err(Error::InvalidRuns);
    }
    let max = max_phys(caps);
    let max_leaf: u64 = if caps.page_2m && caps.page_1g {
        3
    } else if caps.page_2m {
        2
    } else {
        1
    };
    let mut t = match PageTable::new(mem, alloc, 4, max_leaf, max) {
        Ok(t) => t,
        Err(_) => return Err(Error::OutOfMemory),
    };
    proof {
        assert(alloc.used().difference(t.frames()) =~= old(alloc).used());
    }
    let mut k: usize = 0;
    while k < runs.len()
        invariant
            spec::valid(runs@, caps),
            max == spec::max_phys(caps),
            max_leaf == spec::max_leaf(caps),
            t.wf(),
            t.synced(),
            t.spec_levels() == 4,
            t.spec_max_leaf() == max_leaf,
            t.spec_max_phys() == max,
            alloc.inv(),
            t.frames() <= alloc.used(),
            alloc.used().difference(t.frames()) == old(alloc).used(),
            k <= runs@.len(),
            spec::mapped::<F>(t@, runs@, k as int),
        decreases runs@.len() - k,
    {
        let r = &runs[k];
        let ghost pre = t;
        proof {
            proofs::lemma_run(*r, caps);
            proofs::lemma_run_unmapped::<F>(t@, runs@, caps, k as int);
        }
        match t.map_range(alloc, r.start, r.start, r.pages, attrs::<F>(r.memtype)) {
            Ok(()) => {},
            Err(_) => return Err(Error::OutOfMemory),
        }
        proof {
            proofs::lemma_map_run::<F>(pre@, t@, runs@, caps, k as int);
        }
        k += 1;
    }
    proof {
        proofs::lemma_identity::<F>(t@, runs@, caps);
    }
    Ok(t)
}

impl<F: Nested, M: TableMem> Root<F, M> {
    /// Builds the root's identity tables for `runs`, as [`build`] does, with no frame hidden, and
    /// then maps each of `aliases` as a 4 KiB page onto its target, readable only and UC, with
    /// tables from `alloc` too ([`check_aliases`]).
    pub fn new<A: FrameAlloc>(
        runs: &[Run],
        aliases: &[Alias],
        caps: Caps,
        mem: M,
        alloc: &mut A,
    ) -> (r: Result<Self, Error>)
        requires
            mem.inv(),
            mem.contents().dom() =~= Set::<u64>::empty(),
            old(alloc).inv(),
        ensures
            final(alloc).inv(),
            match r {
                Ok(ept) => {
                    &&& spec::valid(runs@, caps)
                    &&& spec::aliases_ok(aliases@, runs@, caps)
                    &&& ept.wf()
                    &&& ept.table().synced()
                    &&& ept.types() == spec::run_types(runs@)
                    &&& ept.hidden() == Set::<u64>::empty()
                    &&& ept.aliases() == spec::alias_map(aliases@)
                    &&& ept.frames() <= final(alloc).used()
                    &&& final(alloc).used().difference(ept.frames()) == old(alloc).used()
                },
                Err(Error::InvalidRuns) => !spec::valid(runs@, caps),
                Err(Error::InvalidAliases) => spec::valid(runs@, caps) && !spec::aliases_ok(
                    aliases@,
                    runs@,
                    caps,
                ),
                Err(Error::OutOfMemory) => spec::valid(runs@, caps) && spec::aliases_ok(
                    aliases@,
                    runs@,
                    caps,
                ),
            },
    {
        if !check(runs, caps) {
            return Err(Error::InvalidRuns);
        }
        if !check_aliases(aliases, runs, caps) {
            return Err(Error::InvalidAliases);
        }
        let mut table = build::<F, M, A>(runs, caps, mem, alloc)?;
        proof {
            proofs::lemma_aliased_start::<F>(table@, runs@, aliases@);
        }
        let mut i: usize = 0;
        while i < aliases.len()
            invariant
                spec::valid(runs@, caps),
                spec::aliases_ok(aliases@, runs@, caps),
                table.wf(),
                table.synced(),
                table.spec_levels() == 4,
                table.spec_max_leaf() == spec::max_leaf(caps),
                table.spec_max_phys() == spec::max_phys(caps),
                alloc.inv(),
                table.frames() <= alloc.used(),
                alloc.used().difference(table.frames()) == old(alloc).used(),
                i <= aliases@.len(),
                spec::aliased::<F>(table@, runs@, aliases@, i as int),
            decreases aliases@.len() - i,
        {
            let a = aliases[i];
            let ghost pre = table;
            proof {
                proofs::lemma_alias_fits(runs@, aliases@, caps, i as int);
            }
            match table.map(alloc, a.page, 1, a.target, alias_attrs::<F>()) {
                Ok(()) => {},
                Err(_) => return Err(Error::OutOfMemory),
            }
            proof {
                proofs::lemma_map_alias::<F>(pre@, table@, runs@, aliases@, caps, i as int);
            }
            i += 1;
        }
        let ept = Root {
            table,
            types: Ghost(spec::run_types(runs@)),
            hidden: Ghost(Set::empty()),
            aliases: Ghost(spec::alias_map(aliases@)),
        };
        proof {
            proofs::lemma_new(ept, runs@, aliases@, caps);
        }
        Ok(ept)
    }

    /// The address of the root table, which the EPT pointer (VMX) or the nested CR3 (SVM) names,
    /// below the bound below which the tables lie.
    pub fn root(&self) -> (root: u64)
        ensures
            root == self.table().spec_root(),
            self.wf() ==> root < self.table().spec_max_phys(),
    {
        self.table.root()
    }

    /// The frame that guest frame `gfn` of the root translates to, and its rights, if the tables
    /// map it (`pages`): a frame that the root reaches, onto itself with every right, or an
    /// alias's page, onto its target, readable only.
    pub fn lookup(&self, gfn: u64) -> (r: Option<(u64, Rights)>)
        requires
            self.wf(),
        ensures
            match r {
                Some((frame, rights)) => {
                    &&& self.pages().contains_key(gfn as nat)
                    &&& self.pages()[gfn as nat] == (Page { frame: frame as nat, rights })
                },
                None => !self.pages().contains_key(gfn as nat),
            },
    {
        if gfn >= MAX_GFN {
            return None;
        }
        let gpa = gfn * 0x1000;
        proof {
            // The tables' view is their walk, which `pages` is, frame by frame.
            proofs::lemma_translations(*self, self.table().contents());
            assert(self.table()@(gpa) == walk::<F>(
                self.table().contents(),
                self.table().spec_root(),
                4,
                ((gfn as nat) * 0x1000) as u64,
            ));
        }
        let leaf = self.table.lookup(gpa)?;
        let offset = if leaf.level == 2 {
            gfn % 512
        } else if leaf.level == 3 {
            gfn % 0x4_0000
        } else {
            0
        };
        proof {
            assert(page_of::<F>(leaf, gfn as nat).frame == leaf.addr / 0x1000 + offset);
        }
        Some((leaf.addr / 0x1000 + offset, F::rights_of(leaf.attrs)))
    }

    /// Hides `frame`, which the root reaches, so that it doesn't anymore: its 4 KiB page leaves the
    /// tables, after splitting the large page around it. The tables that the splits take come from
    /// `alloc`; if it runs out, nothing that the root reaches changes.
    pub fn hide<A: FrameAlloc>(&mut self, alloc: &mut A, frame: u64) -> (r: Result<(), Error>)
        requires
            old(self).wf(),
            old(self).table().synced(),
            old(self).types().contains_key(frame),
            !old(self).hidden().contains(frame),
            old(alloc).inv(),
            old(self).frames() <= old(alloc).used(),
        ensures
            final(self).wf(),
            final(self).table().synced(),
            final(self).types() == old(self).types(),
            final(self).aliases() == old(self).aliases(),
            final(self).table().spec_root() == old(self).table().spec_root(),
            final(alloc).inv(),
            final(self).frames() <= final(alloc).used(),
            final(alloc).used().difference(final(self).frames()) == old(alloc).used().difference(
                old(self).frames(),
            ),
            match r {
                Ok(()) => final(self).hidden() == old(self).hidden().insert(frame),
                Err(e) => e == Error::OutOfMemory && final(self).hidden() == old(self).hidden(),
            },
            crate::child::spec::old_or_new_pages(
                old(self).memories(),
                final(self).memories(),
                old(self).pages(),
                final(self).pages(),
            ),
            final(self).steps_from(old(self)),
    {
        proof {
            proofs::lemma_visible(*self, frame);
            self.table.lemma_leaf(frame);
            self.table.lemma_disciplined_start();
        }
        let mut level: u64 = match self.table.lookup(frame) {
            Some(leaf) => leaf.level,
            None => 1,
        };
        while level > 1
            invariant
                self.wf(),
                self.table().synced(),
                self.types() == old(self).types(),
                self.hidden() == old(self).hidden(),
                self.aliases() == old(self).aliases(),
                self.table().same_shape(&old(self).table()),
                self.types().contains_key(frame),
                !self.hidden().contains(frame),
                alloc.inv(),
                self.frames() <= alloc.used(),
                alloc.used().difference(self.frames()) == old(alloc).used().difference(
                    old(self).frames(),
                ),
                1 <= level <= 3,
                self.table@(frame) matches Some(leaf) && leaf.level == level,
                old(self).history().len() <= self.history().len(),
                forall|k: int|
                    0 <= k < old(self).history().len() ==> #[trigger] self.history()[k] == old(
                        self,
                    ).history()[k],
                forall|k: int|
                    old(self).history().len() <= k < self.history().len()
                        ==> crate::child::spec::translations::<F>(
                        #[trigger] self.history()[k],
                        old(self).table().spec_root(),
                    ) == old(self).pages(),
                self.steps_from(old(self)),
            decreases level,
        {
            let ghost pre = *self;
            match self.table.split(alloc, frame, level) {
                Ok(()) => {},
                Err(_) => {
                    proof {
                        proofs::lemma_old_or_new_pages(*old(self), *self);
                    }
                    return Err(Error::OutOfMemory);
                },
            }
            proof {
                proofs::lemma_split(pre, *self, frame, level as nat);
                proofs::lemma_split_history(pre, *self, *old(self));
                assert forall|k: int|
                    0 <= k < pre.history().len() implies #[trigger] self.history()[k]
                    == pre.history()[k] by {
                    assert(self.history().subrange(0, pre.history().len() as int)[k]
                        == self.history()[k]);
                }
                proofs::lemma_steps_from(*old(self), pre, *self);
            }
            level -= 1;
        }
        let ghost pre = *self;
        self.table.unmap(frame, 1);
        self.hidden = Ghost(self.hidden@.insert(frame));
        proof {
            proofs::lemma_hide(pre, *self, frame);
            proofs::lemma_write_history(pre, *self, *old(self));
            proofs::lemma_old_or_new_pages(*old(self), *self);
            proofs::lemma_steps_from(*old(self), pre, *self);
        }
        Ok(())
    }

    /// Reveals `frame`, which it hid, with the memory type `memtype`: its 4 KiB page comes back
    /// into the slot that it left, so it needs no memory.
    pub fn reveal(&mut self, frame: u64, memtype: u8)
        requires
            old(self).wf(),
            old(self).table().synced(),
            old(self).hidden().contains(frame),
            spec::memtype_ok(memtype),
        ensures
            final(self).wf(),
            final(self).table().synced(),
            final(self).types() == old(self).types().insert(frame, memtype),
            final(self).hidden() == old(self).hidden().remove(frame),
            final(self).aliases() == old(self).aliases(),
            final(self).frames() == old(self).frames(),
            final(self).table().spec_root() == old(self).table().spec_root(),
            crate::child::spec::old_or_new_pages(
                old(self).memories(),
                final(self).memories(),
                old(self).pages(),
                final(self).pages(),
            ),
            final(self).steps_from(old(self)),
    {
        let ghost pre = *self;
        proof {
            proofs::lemma_hidden(*self, frame);
            self.table.lemma_disciplined_start();
        }
        self.table.remap(frame, 1, frame, attrs::<F>(memtype));
        self.types = Ghost(self.types@.insert(frame, memtype));
        self.hidden = Ghost(self.hidden@.remove(frame));
        proof {
            proofs::lemma_reveal(pre, *self, frame, memtype);
            proofs::lemma_write_history(pre, *self, pre);
            proofs::lemma_old_or_new_pages(pre, *self);
            proofs::lemma_steps_from(pre, pre, *self);
        }
    }

    /// Splits the pages that cross `b`, a frame's address, with tables from `alloc`, until none
    /// does: at most two, from 1 GiB to 2 MiB to 4 KiB. Every frame keeps its translation and
    /// memory type, and only page sizes change, so a boundary that no page crossed stays one. It
    /// returns whether a page crossed `b`. If `alloc` runs out, it stops, with the frames that
    /// the root reaches and their memory types unchanged. A change of memory types across `b`
    /// must wait until no processor caches the pages that crossed it.
    pub fn split_at<A: FrameAlloc>(&mut self, alloc: &mut A, b: u64) -> (r: Result<bool, Error>)
        requires
            old(self).wf(),
            old(self).table().synced(),
            old(alloc).inv(),
            old(self).frames() <= old(alloc).used(),
            b < GPA_END,
            b % 0x1000 == 0,
        ensures
            final(self).wf(),
            final(self).table().synced(),
            final(self).types() == old(self).types(),
            final(self).hidden() == old(self).hidden(),
            final(self).aliases() == old(self).aliases(),
            final(self).table().same_shape(&old(self).table()),
            final(alloc).inv(),
            final(self).frames() <= final(alloc).used(),
            final(alloc).used().difference(final(self).frames()) == old(alloc).used().difference(
                old(self).frames(),
            ),
            forall|c: u64|
                spec::clean(old(self).table()@, c) ==> #[trigger] spec::clean(
                    final(self).table()@,
                    c,
                ),
            match r {
                Ok(crossed) => {
                    &&& spec::clean(final(self).table()@, b)
                    &&& crossed == !spec::clean(old(self).table()@, b)
                },
                Err(e) => e == Error::OutOfMemory,
            },
            crate::child::spec::old_or_new_pages(
                old(self).memories(),
                final(self).memories(),
                old(self).pages(),
                final(self).pages(),
            ),
            final(self).steps_from(old(self)),
    {
        let mut crossed = false;
        proof {
            self.table.lemma_disciplined_start();
        }
        loop
            invariant
                self.wf(),
                self.table().synced(),
                self.types() == old(self).types(),
                self.hidden() == old(self).hidden(),
                self.aliases() == old(self).aliases(),
                self.table().same_shape(&old(self).table()),
                alloc.inv(),
                self.frames() <= alloc.used(),
                alloc.used().difference(self.frames()) == old(alloc).used().difference(
                    old(self).frames(),
                ),
                b < GPA_END,
                b % 0x1000 == 0,
                forall|c: u64|
                    spec::clean(old(self).table()@, c) ==> #[trigger] spec::clean(self.table()@, c),
                crossed ==> !spec::clean(old(self).table()@, b),
                !crossed ==> *self == *old(self),
                old(self).history().len() <= self.history().len(),
                forall|k: int|
                    0 <= k < old(self).history().len() ==> #[trigger] self.history()[k] == old(
                        self,
                    ).history()[k],
                forall|k: int|
                    old(self).history().len() <= k < self.history().len()
                        ==> crate::child::spec::translations::<F>(
                        #[trigger] self.history()[k],
                        old(self).table().spec_root(),
                    ) == old(self).pages(),
                self.steps_from(old(self)),
            decreases self.table()@(b)->0.level,
        {
            proof {
                self.table.lemma_leaf(b);
                assert(spec::reaches::<F>(
                    self.table()@(b),
                    self.types(),
                    self.hidden(),
                    self.aliases(),
                    b,
                ));
                proofs::lemma_old_or_new_pages(*old(self), *self);
            }
            let leaf = match self.table.lookup(b) {
                Some(leaf) => leaf,
                None => {
                    proof {
                        proofs::lemma_clean(*self, b);
                    }
                    return Ok(crossed);
                },
            };
            // A 4 KiB page doesn't cross `b`, a frame's address, even an alias's, whose address is
            // its target's.
            if leaf.level == 1 || leaf.addr == b {
                proof {
                    proofs::lemma_clean(*self, b);
                }
                return Ok(crossed);
            }
            let ghost pre = *self;
            proof {
                assert(!spec::clean(self.table()@, b));
            }
            if self.table.split(alloc, b, leaf.level).is_err() {
                proof {
                    assert forall|c: u64|
                        spec::clean(old(self).table()@, c) implies #[trigger] spec::clean(
                        self.table()@,
                        c,
                    ) by {
                        assert(spec::clean(pre.table()@, c));
                    }
                }
                return Err(Error::OutOfMemory);
            }
            proof {
                proofs::lemma_split(pre, *self, b, leaf.level as nat);
                proofs::lemma_split_history(pre, *self, *old(self));
                assert forall|c: u64|
                    spec::clean(old(self).table()@, c) implies #[trigger] spec::clean(
                    self.table()@,
                    c,
                ) by {
                    proofs::lemma_split_clean(pre, *self, b, leaf.level as nat, c);
                }
                assert forall|k: int|
                    0 <= k < pre.history().len() implies #[trigger] self.history()[k]
                    == pre.history()[k] by {
                    assert(self.history().subrange(0, pre.history().len() as int)[k]
                        == self.history()[k]);
                }
                proofs::lemma_steps_from(*old(self), pre, *self);
            }
            crossed = true;
        }
    }

    /// Gives the frames of `run`, which the root's tables map or hid, the run's memory type: the
    /// root's MTRR writes change the host physical-type map. It first splits the large pages
    /// that cross the run's ends, with tables from `alloc`, so that the other pages keep their
    /// size; if `alloc` runs out, the memory types are unchanged. A hidden frame keeps its slot,
    /// and takes the new type when it comes back. While processors run the root, call
    /// [`Root::split_at`] and [`Root::retype_within`] instead, and have them flush in
    /// between: a processor must never hold the translation of a split page together with
    /// translations of its parts of another memory type (the SDM's TLB rules for page-size
    /// changes; CVE-2018-12207).
    pub fn retype<A: FrameAlloc>(&mut self, alloc: &mut A, run: Run) -> (r: Result<(), Error>)
        requires
            old(self).wf(),
            old(self).table().synced(),
            old(alloc).inv(),
            old(self).frames() <= old(alloc).used(),
            spec::run_ok(run, GPA_END),
            forall|f: u64|
                spec::in_run(run, f) && f % 0x1000 == 0 ==> #[trigger] old(
                    self,
                ).types().contains_key(f),
        ensures
            final(self).wf(),
            final(self).table().synced(),
            final(self).hidden() == old(self).hidden(),
            final(self).aliases() == old(self).aliases(),
            final(self).table().spec_root() == old(self).table().spec_root(),
            final(alloc).inv(),
            final(self).frames() <= final(alloc).used(),
            final(alloc).used().difference(final(self).frames()) == old(alloc).used().difference(
                old(self).frames(),
            ),
            match r {
                Ok(()) => final(self).types() == spec::retyped(
                    old(self).types(),
                    run,
                    (run.start + spec::size(run.pages)) as u64,
                ),
                Err(e) => e == Error::OutOfMemory && final(self).types() == old(self).types(),
            },
            crate::child::spec::old_or_new_pages(
                old(self).memories(),
                final(self).memories(),
                old(self).pages(),
                final(self).pages(),
            ),
            final(self).steps_from(old(self)),
    {
        let end = run.start + run.pages * 0x1000;
        let ghost start = *self;
        self.split_at(alloc, run.start)?;
        let ghost split = *self;
        proof {
            if end >= GPA_END {
                self.table.lemma_disciplined_start();
            }
        }
        let second = if end < GPA_END {
            self.split_at(alloc, end)
        } else {
            Ok(false)
        };
        proof {
            crate::child::proofs::lemma_old_or_new_pages_chain(
                start.memories(),
                split.memories(),
                self.memories(),
                start.pages(),
                split.pages(),
                self.pages(),
            );
            proofs::lemma_steps_from(start, split, *self);
        }
        second?;
        proof {
            if end == GPA_END {
                proofs::lemma_clean_end(*self);
            }
        }
        let ghost both = *self;
        self.retype_within(run);
        proof {
            crate::child::proofs::lemma_old_or_new_pages_chain(
                start.memories(),
                both.memories(),
                self.memories(),
                start.pages(),
                both.pages(),
                self.pages(),
            );
            proofs::lemma_steps_from(start, both, *self);
        }
        Ok(())
    }

    /// Gives the frames of `run`, which the root's tables map or hid, the run's memory type, when
    /// no page crosses the run's ends ([`Root::split_at`]). It splits no page, so it needs no
    /// memory and keeps every boundary that no page crossed. A hidden frame keeps its slot, and
    /// takes the new type when it comes back.
    // Its own prover, with the loop keeping what it changes only through the opaque `retype_kept`:
    // in the crate's shared prover, the loop's check ran past the crate's rlimit under one of the
    // stability workflow's random seeds (smt.random_seed=2), and with its own prover alone under
    // another (3).
    #[verifier::spinoff_prover]
    pub fn retype_within(&mut self, run: Run)
        requires
            old(self).wf(),
            old(self).table().synced(),
            spec::run_ok(run, GPA_END),
            forall|f: u64|
                spec::in_run(run, f) && f % 0x1000 == 0 ==> #[trigger] old(
                    self,
                ).types().contains_key(f),
            spec::clean(old(self).table()@, run.start),
            spec::clean(old(self).table()@, (run.start + spec::size(run.pages)) as u64),
        ensures
            final(self).wf(),
            final(self).table().synced(),
            final(self).hidden() == old(self).hidden(),
            final(self).aliases() == old(self).aliases(),
            final(self).table().spec_root() == old(self).table().spec_root(),
            final(self).table().same_shape(&old(self).table()),
            final(self).frames() == old(self).frames(),
            final(self).types() == spec::retyped(
                old(self).types(),
                run,
                (run.start + spec::size(run.pages)) as u64,
            ),
            forall|c: u64|
                spec::clean(old(self).table()@, c) ==> #[trigger] spec::clean(
                    final(self).table()@,
                    c,
                ),
            crate::child::spec::old_or_new_pages(
                old(self).memories(),
                final(self).memories(),
                old(self).pages(),
                final(self).pages(),
            ),
            final(self).steps_from(old(self)),
    {
        let end = run.start + run.pages * 0x1000;
        proof {
            assert(self.types() =~= spec::retyped(self.types(), run, run.start));
            proofs::lemma_retype_kept_start(*self);
        }
        let ghost types = self.types();
        let mut gpa = run.start;
        while gpa < end
            invariant
                self.wf(),
                self.table().synced(),
                self.retype_kept(old(self)),
                types == old(self).types(),
                self.types() == spec::retyped(types, run, gpa),
                forall|f: u64|
                    spec::in_run(run, f) && f % 0x1000 == 0 ==> #[trigger] types.contains_key(f),
                spec::memtype_ok(run.memtype),
                end == run.start + spec::size(run.pages),
                end <= GPA_END,
                end % 0x1000 == 0,
                run.start <= gpa <= end,
                gpa % 0x1000 == 0,
                spec::clean(self.table()@, gpa),
                spec::clean(self.table()@, end),
            decreases end - gpa,
        {
            let ghost pre = *self;
            proof {
                self.table.lemma_leaf(gpa);
                assert(types.contains_key(gpa));
                proofs::lemma_retype_at(*self, gpa, run, types);
            }
            match self.table.lookup(gpa) {
                Some(leaf) => {
                    let size: u64 = if leaf.level == 1 {
                        0x1000
                    } else if leaf.level == 2 {
                        0x20_0000
                    } else {
                        0x4000_0000
                    };
                    proof {
                        let s = page_size(leaf.level as nat);
                        assert(size == s);
                        assert(!(leaf.addr < gpa < leaf.addr + s));
                        assert(leaf.addr == gpa);
                        assert(!(leaf.addr < end < leaf.addr + s));
                    }
                    self.table.protect(gpa, leaf.level, attrs::<F>(run.memtype));
                    self.types = Ghost(spec::retyped(types, run, (gpa + size) as u64));
                    proof {
                        assert(pre.types().contains_key(gpa));
                        proofs::lemma_retype_page(pre, *self, gpa, run, types);
                        proofs::lemma_page_end(pre, gpa);
                        let a = spec::attrs::<F>(run.memtype);
                        proofs::lemma_protect_clean(pre, *self, gpa, a, (gpa + size) as u64);
                        proofs::lemma_protect_clean(pre, *self, gpa, a, end);
                        proofs::lemma_retype_kept_page(*old(self), pre, *self, gpa, a);
                    }
                    gpa += size;
                },
                None => {
                    self.types = Ghost(spec::retyped(types, run, (gpa + 0x1000) as u64));
                    proof {
                        proofs::lemma_frames_between(gpa, end);
                        proofs::lemma_retype_hidden(pre, *self, gpa, run, types);
                        proofs::lemma_retype_kept_hidden(*old(self), pre, *self);
                        proofs::lemma_hidden_end(pre, gpa);
                    }
                    gpa += 0x1000;
                },
            }
        }
        proof {
            proofs::lemma_retype_kept_end(*old(self), *self);
        }
    }
}

} // verus!
