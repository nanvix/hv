// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's identity EPT (docs/architecture/memory.md): each frame that the root may reach, at
//! its own address, readable, writable, and executable, with the memory type that the host's
//! physical-type map gives it, and IPAT clear, so that the root's PAT applies (PLAN §4.3).

use vstd::prelude::*;

use hv_paging::ept::{Attrs, Ept};
use hv_paging::mem::{FrameAlloc, TableMem};
use hv_paging::table::PageTable;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The end of the guest-physical addresses that 4-level EPT translates: 256 TiB.
pub const GPA_END: u64 = 0x1_0000_0000_0000;

/// Frames that the root reaches at their own addresses, with the EPT memory type of their
/// mappings: UC (0), WC (1), WT (4), WP (5), or WB (6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Run {
    /// The address of the first frame, 4 KiB aligned.
    pub start: u64,
    /// The number of 4 KiB frames, at least 1.
    pub pages: u64,
    pub memtype: u8,
}

/// What the processor supports: the large pages of IA32_VMX_EPT_VPID_CAP, and MAXPHYADDR.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Caps {
    /// Bit 16: an EPT PDE may map a 2 MiB page.
    pub page_2m: bool,
    /// Bit 17: an EPT PDPTE may map a 1 GiB page.
    pub page_1g: bool,
    /// MAXPHYADDR (CPUID.80000008H:EAX\[7:0\]).
    pub maxphyaddr: u64,
}

/// The end of the frames that the root's EPT maps, and that hold its tables: 2^MAXPHYADDR, but
/// no more than [`GPA_END`].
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

/// Whether the root's EPT can map `r`, below `max`.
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

/// Whether the root's EPT can map `runs` on a processor with `caps`: [`spec::valid`].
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

/// Why `build` failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// `check` rejects the runs.
    InvalidRuns,
    /// The allocator ran out of frames for the tables.
    OutOfMemory,
}

/// The root's identity EPT, as deposits and withdrawals change it: the frames of the runs that
/// it was built from, with their memory types, but those that it hid, which the root can't
/// reach. A hidden frame keeps the slot that it left in the tables, so it comes back without
/// memory.
pub struct RootEpt<M: TableMem> {
    table: PageTable<Ept, M>,
    #[allow(dead_code)]
    types: Ghost<IMap<u64, u8>>,
    #[allow(dead_code)]
    hidden: Ghost<Set<u64>>,
}

/// The attributes of the root's mappings with memory type `memtype`.
fn attrs(memtype: u8) -> (a: Attrs)
    ensures
        a == spec::attrs(memtype),
{
    Attrs { read: true, write: true, execute: true, memtype, ipat: false, mark: false }
}

/// Builds the root's identity EPT for `runs` in `mem`, which holds no table, with frames from
/// `alloc`: 4-level tables that map each frame of the runs at its own address, readable,
/// writable, and executable, with the run's memory type and IPAT clear, and nothing else
/// ([`spec::identity`]). They use 1 GiB and 2 MiB pages wherever `caps` and the runs allow. Their
/// frames come from `alloc`, which held none of them before. If `alloc` runs out of frames, the
/// tables built so far stay allocated: hv builds the root's EPT once, at boot, where that failure
/// stops hv.
pub fn build<M: TableMem, A: FrameAlloc>(runs: &[Run], caps: Caps, mem: M, alloc: &mut A) -> (r:
    Result<PageTable<Ept, M>, Error>)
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
                &&& t.spec_levels() == 4
                &&& t.spec_max_leaf() == spec::max_leaf(caps)
                &&& t.spec_max_phys() == spec::max_phys(caps)
                &&& spec::identity(t@, runs@)
                &&& t.frames() <= final(alloc).used()
                &&& final(alloc).used().difference(t.frames()) == old(alloc).used()
            },
            Err(Error::InvalidRuns) => !spec::valid(runs@, caps),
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
            t.spec_levels() == 4,
            t.spec_max_leaf() == max_leaf,
            t.spec_max_phys() == max,
            alloc.inv(),
            t.frames() <= alloc.used(),
            alloc.used().difference(t.frames()) == old(alloc).used(),
            k <= runs@.len(),
            spec::mapped(t@, runs@, k as int),
        decreases runs@.len() - k,
    {
        let r = &runs[k];
        let ghost pre = t;
        proof {
            proofs::lemma_run(*r, caps);
            proofs::lemma_run_unmapped(t@, runs@, caps, k as int);
        }
        match t.map_range(alloc, r.start, r.start, r.pages, attrs(r.memtype)) {
            Ok(()) => {},
            Err(_) => return Err(Error::OutOfMemory),
        }
        proof {
            proofs::lemma_map_run(pre@, t@, runs@, caps, k as int);
        }
        k += 1;
    }
    proof {
        proofs::lemma_identity(t@, runs@, caps);
    }
    Ok(t)
}

impl<M: TableMem> RootEpt<M> {
    /// Builds the root's identity EPT for `runs`, as [`build`] does, with no frame hidden.
    pub fn new<A: FrameAlloc>(runs: &[Run], caps: Caps, mem: M, alloc: &mut A) -> (r: Result<
        Self,
        Error,
    >)
        requires
            mem.inv(),
            mem.contents().dom() =~= Set::<u64>::empty(),
            old(alloc).inv(),
        ensures
            final(alloc).inv(),
            match r {
                Ok(ept) => {
                    &&& spec::valid(runs@, caps)
                    &&& ept.wf()
                    &&& ept.types() == spec::run_types(runs@)
                    &&& ept.hidden() == Set::<u64>::empty()
                    &&& ept.frames() <= final(alloc).used()
                    &&& final(alloc).used().difference(ept.frames()) == old(alloc).used()
                },
                Err(Error::InvalidRuns) => !spec::valid(runs@, caps),
                Err(Error::OutOfMemory) => spec::valid(runs@, caps),
            },
    {
        let table = build(runs, caps, mem, alloc)?;
        let ept = RootEpt {
            table,
            types: Ghost(spec::run_types(runs@)),
            hidden: Ghost(Set::empty()),
        };
        proof {
            proofs::lemma_new(ept, runs@, caps);
        }
        Ok(ept)
    }

    /// The address of the root table, which the EPT pointer names.
    pub fn root(&self) -> (root: u64)
        ensures
            root == self.table().spec_root(),
    {
        self.table.root()
    }

    /// Hides `frame`, which the root reaches, so that it doesn't anymore: its 4 KiB page leaves the
    /// tables, after splitting the large page around it. The tables that the splits take come from
    /// `alloc`; if it runs out, nothing that the root reaches changes.
    pub fn hide<A: FrameAlloc>(&mut self, alloc: &mut A, frame: u64) -> (r: Result<(), Error>)
        requires
            old(self).wf(),
            old(self).types().contains_key(frame),
            !old(self).hidden().contains(frame),
            old(alloc).inv(),
            old(self).frames() <= old(alloc).used(),
        ensures
            final(self).wf(),
            final(self).types() == old(self).types(),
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
    {
        proof {
            proofs::lemma_visible(*self, frame);
            self.table.lemma_leaf(frame);
        }
        let mut level: u64 = match self.table.lookup(frame) {
            Some(leaf) => leaf.level,
            None => 1,
        };
        while level > 1
            invariant
                self.wf(),
                self.types() == old(self).types(),
                self.hidden() == old(self).hidden(),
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
            decreases level,
        {
            let ghost pre = *self;
            match self.table.split(alloc, frame, level) {
                Ok(()) => {},
                Err(_) => return Err(Error::OutOfMemory),
            }
            proof {
                proofs::lemma_split(pre, *self, frame, level as nat);
            }
            level -= 1;
        }
        let ghost pre = *self;
        self.table.unmap(frame, 1);
        self.hidden = Ghost(self.hidden@.insert(frame));
        proof {
            proofs::lemma_hide(pre, *self, frame);
        }
        Ok(())
    }

    /// Reveals `frame`, which it hid, with the memory type `memtype`: its 4 KiB page comes back
    /// into the slot that it left, so it needs no memory.
    pub fn reveal(&mut self, frame: u64, memtype: u8)
        requires
            old(self).wf(),
            old(self).hidden().contains(frame),
            spec::memtype_ok(memtype),
        ensures
            final(self).wf(),
            final(self).types() == old(self).types().insert(frame, memtype),
            final(self).hidden() == old(self).hidden().remove(frame),
            final(self).frames() == old(self).frames(),
            final(self).table().spec_root() == old(self).table().spec_root(),
    {
        let ghost pre = *self;
        proof {
            proofs::lemma_hidden(*self, frame);
        }
        self.table.remap(frame, 1, frame, attrs(memtype));
        self.types = Ghost(self.types@.insert(frame, memtype));
        self.hidden = Ghost(self.hidden@.remove(frame));
        proof {
            proofs::lemma_reveal(pre, *self, frame, memtype);
        }
    }
}

} // verus!
