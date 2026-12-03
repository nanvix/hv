// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The interfaces through which the partition and memory calls change what other components own:
//! a child's address space (its EPT), and what the CPUs cache of the address spaces.
//!
//! Their views are hv-spec's: the components that implement them refine their part of hv-spec's
//! state, as the partition table refines its own (docs/architecture/memory.md).

use hv_mm::frames::Frames;
#[cfg(verus_only)]
use hv_mm::table::PARTITIONS;
#[cfg(verus_only)]
use hv_spec::prim::{CpuId, Frame, Gfn, Mapping};
#[cfg(verus_only)]
use hv_spec::state::Cpu;
use vstd::prelude::*;

#[cfg(test)]
pub mod mock;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// The largest guest frame of a child, plus one: hv's EPTs have 4 levels, so a child's
/// guest-physical addresses have 48 bits.
pub const MAX_GFN: u64 = 1 << 36;

/// hv's pool has no free frame for a table that a change needs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoMemory;

/// The access rights of a guest page.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rights {
    pub read: bool,
    pub write: bool,
    pub execute: bool,
}

/// A child's address space: the EPT that translates its guest frames to host frames, 4 KiB at a
/// time, write-back. The child's PAT is in effect where the CPUs self-snoop; where they don't, the
/// EPT ignores it, so that every access is write-back and the child can't make an incoherent alias
/// of a frame that the root maps too (docs/abi.md, MapGpaPages).
///
/// Its tables are pool frames that hold the child's metadata: they come from hv's pool as the
/// address space grows, and go back to it when they empty, so an address space that maps nothing
/// keeps only its root table. The root table stays the same for as long as the address space
/// lives, so an EPT pointer that names it stays valid. It never invalidates what CPUs cache: its
/// callers do that once a change removes or narrows a translation.
pub trait AddressSpace: Sized {
    /// The translations, by guest frame.
    spec fn view(&self) -> Map<Gfn, Mapping>;

    /// The pool frames that hold its tables.
    spec fn tables(&self) -> Set<Frame>;

    /// The pool frame that holds its root table, one of its tables.
    spec fn root_table(&self) -> Frame;

    spec fn wf(&self) -> bool;

    /// An empty address space for child `p`, with a root table from the pool. When it fails, the
    /// frames are as they were.
    fn new(frames: &mut Frames, p: u16) -> (r: Result<Self, NoMemory>)
        requires
            old(frames).wf(),
            0 < p < PARTITIONS,
        ensures
            final(frames).wf(),
            final(frames).capacity() == old(frames).capacity(),
            match r {
                Ok(space) => {
                    &&& space.wf()
                    &&& space.view().is_empty()
                    &&& spec::retabled(
                        old(frames)@,
                        final(frames)@,
                        p as nat,
                        Set::empty(),
                        space.tables(),
                    )
                },
                Err(_) => final(frames)@ == old(frames)@,
            },
    ;

    /// The physical address of the root table, which the EPT pointer names: the address of the
    /// root table's frame, which is one of the address space's tables.
    fn root(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r as nat == self.root_table() * 4096,
            self.tables().contains(self.root_table()),
    ;

    /// Whether the address space translates no guest frame.
    fn is_empty(&self) -> (empty: bool)
        requires
            self.wf(),
        ensures
            empty == self.view().is_empty(),
    ;

    /// The frame that guest frame `gfn` translates to, and its rights, if it's mapped.
    fn lookup(&self, gfn: u64) -> (r: Option<(u64, Rights)>)
        requires
            self.wf(),
        ensures
            match r {
                Some((frame, rights)) => {
                    &&& self.view().contains_key(gfn as nat)
                    &&& self.view()[gfn as nat] == (Mapping { frame: frame as nat, perms: rights@ })
                },
                None => !self.view().contains_key(gfn as nat),
            },
    ;

    /// Maps guest frame `gfn` of child `p`, which isn't mapped, to frame `frame` with rights
    /// `rights`, which are readable. The tables it adds come from the pool; when it fails, the
    /// translations are unchanged.
    fn map(&mut self, frames: &mut Frames, p: u16, gfn: u64, frame: u64, rights: Rights) -> (r:
        Result<(), NoMemory>)
        requires
            old(self).wf(),
            old(frames).wf(),
            0 < p < PARTITIONS,
            old(self).tables() <= spec::pool_of(old(frames)@, p as nat),
            gfn < MAX_GFN,
            !old(self).view().contains_key(gfn as nat),
            rights.read,
        ensures
            final(self).wf(),
            final(self).root_table() == old(self).root_table(),
            final(frames).wf(),
            final(frames).capacity() == old(frames).capacity(),
            spec::retabled(
                old(frames)@,
                final(frames)@,
                p as nat,
                old(self).tables(),
                final(self).tables(),
            ),
            r is Ok ==> final(self).view() == old(self).view().insert(
                gfn as nat,
                Mapping { frame: frame as nat, perms: rights@ },
            ),
            r is Err ==> final(self).view() == old(self).view(),
    ;

    /// Unmaps guest frame `gfn` of child `p`, if it's mapped, and returns the frame it translated
    /// to. It needs no memory, and returns the tables that empty to the pool.
    fn unmap(&mut self, frames: &mut Frames, p: u16, gfn: u64) -> (r: Option<u64>)
        requires
            old(self).wf(),
            old(frames).wf(),
            0 < p < PARTITIONS,
            old(self).tables() <= spec::pool_of(old(frames)@, p as nat),
        ensures
            final(self).wf(),
            final(self).root_table() == old(self).root_table(),
            final(frames).wf(),
            final(frames).capacity() == old(frames).capacity(),
            final(self).tables() <= old(self).tables(),
            spec::retabled(
                old(frames)@,
                final(frames)@,
                p as nat,
                old(self).tables(),
                final(self).tables(),
            ),
            final(self).view() == old(self).view().remove(gfn as nat),
            match r {
                Some(frame) => {
                    &&& old(self).view().contains_key(gfn as nat)
                    &&& old(self).view()[gfn as nat].frame == frame as nat
                },
                None => !old(self).view().contains_key(gfn as nat),
            },
    ;

    /// Gives guest frame `gfn`, which is mapped, the rights `rights`, which are readable. It
    /// needs no memory.
    fn protect(&mut self, gfn: u64, rights: Rights)
        requires
            old(self).wf(),
            old(self).view().contains_key(gfn as nat),
            rights.read,
        ensures
            final(self).wf(),
            final(self).root_table() == old(self).root_table(),
            final(self).tables() == old(self).tables(),
            final(self).view() == old(self).view().insert(
                gfn as nat,
                Mapping { perms: rights@, ..old(self).view()[gfn as nat] },
            ),
    ;

    /// Returns every table of child `p`'s address space, which maps nothing, to the pool.
    fn destroy(self, frames: &mut Frames, p: u16)
        requires
            self.wf(),
            self.view().is_empty(),
            old(frames).wf(),
            0 < p < PARTITIONS,
            self.tables() <= spec::pool_of(old(frames)@, p as nat),
        ensures
            final(frames).wf(),
            final(frames).capacity() == old(frames).capacity(),
            spec::retabled(old(frames)@, final(frames)@, p as nat, self.tables(), Set::empty()),
    ;
}

/// What the CPUs cache of the address spaces, and the cross-CPU invalidation that keeps it safe
/// (§4.5, T4): hv's mailboxes and NMI kicks, and each CPU's comparison of generations when it
/// enters a partition.
pub trait Shootdown {
    /// The CPUs: what each runs, the generation that it last flushed for each partition, and the
    /// translations that it may cache.
    spec fn cpus(&self) -> Map<CpuId, Cpu>;

    /// Has every CPU that runs partition `p` (for the root, every CPU in root mode) flush `p`'s
    /// translations and record `generation`, and returns once each one has. The others flush
    /// `p` when they next enter it, because the generation that they recorded is behind.
    fn invalidate(&mut self, p: u16, generation: u64)
        ensures
            final(self).cpus() == spec::invalidated(old(self).cpus(), p as nat, generation as nat),
    ;

    /// Has every CPU flush partition `p`'s translations and record `generation`, and returns once
    /// each one has. A partition's identifier and its EPT root are the tags under which CPUs
    /// cache its translations, so hv reuses them only after this (T4).
    fn retire(&mut self, p: u16, generation: u64)
        ensures
            final(self).cpus() == spec::retired(old(self).cpus(), p as nat, generation as nat),
    ;
}

} // verus!
