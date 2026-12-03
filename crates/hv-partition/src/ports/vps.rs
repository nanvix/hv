// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The children's VPs (§4.4): the directory through which hv finds a child and its VPs without the
//! lock that serializes the partition, memory, and VP calls, since DispatchVp doesn't take it.
//!
//! The directory has an entry per slot of the partition table, which hv allocates at boot and
//! never frees: the phase of the child in the slot, and a run-owner word per VP, which points at
//! the VP's record, pool frames that hold its control block, registers, and CPUID table. A
//! dispatch reads them, and a VP of a child in setup never runs. The partition calls keep the
//! phases in step with the table, under the lock (see "VP run ownership" in
//! docs/architecture/partitions-and-world-switch.md).
//!
//! The VPs' view is the lock holder's: its VPs are idle, since a dispatch, which runs a VP outside
//! the lock, is invisible from inside it, and their registers, activity, and pending events are as
//! the lock holder last read them. Those are exact while nothing can run the VP: when its child is
//! in setup, and while the lock holder holds it.

use hv_mm::frames::Frames;
#[cfg(verus_only)]
use hv_mm::table::PARTITIONS;
#[cfg(verus_only)]
use hv_spec::prim::Frame;
#[cfg(verus_only)]
use hv_spec::state::{Activity, Phase, RunState, Vp};
use vstd::prelude::*;

use super::NoMemory;
#[cfg(verus_only)]
use super::spec::{pool_of, retabled};

#[cfg(test)]
pub mod mock;

verus! {

/// The most VPs that a child can have (hv-abi's `discovery::MAX_VPS`): VP indices are below it.
pub const MAX_VPS: u32 = 256;

/// A call found the VP that it needs idle running, on CPU `cpu`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Running {
    pub cpu: u32,
}

/// The VP directory.
pub trait Vps: Sized {
    /// The phase of the child in slot `p`, as a dispatch reads it, or `None` if the slot holds no
    /// child.
    spec fn phase(&self, p: nat) -> Option<Phase>;

    /// The VPs of the child in slot `p`, by index, as the lock holder sees them.
    spec fn vps(&self, p: nat) -> Map<nat, Vp>;

    /// The pool frames that hold the records of the VPs of the child in slot `p`.
    spec fn metadata(&self, p: nat) -> Set<Frame>;

    spec fn wf(&self) -> bool;

    /// Slot `p`, which holds no child, holds a new child in setup.
    fn open(&mut self, p: u16)
        requires
            old(self).wf(),
            0 < p < PARTITIONS,
            old(self).phase(p as nat) is None,
        ensures
            final(self).wf(),
            final(self).phase(p as nat) == Some(Phase::Setup),
            forall|q: nat| q != p ==> #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
    ;

    /// The setup of child `p` ends: its VPs can run.
    fn finalize(&mut self, p: u16)
        requires
            old(self).wf(),
            old(self).phase(p as nat) == Some(Phase::Setup),
        ensures
            final(self).wf(),
            final(self).phase(p as nat) == Some(Phase::Finalized),
            forall|q: nat| q != p ==> #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
    ;

    /// Child `p`, which has no VPs, is gone, and its slot holds no child.
    fn close(&mut self, p: u16)
        requires
            old(self).wf(),
            old(self).phase(p as nat) is Some,
            old(self).vps(p as nat).is_empty(),
        ensures
            final(self).wf(),
            final(self).phase(p as nat) is None,
            forall|q: nat| q != p ==> #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
    ;

    /// Whether child `p` has no VPs.
    fn is_empty(&self, p: u16) -> (empty: bool)
        requires
            self.wf(),
        ensures
            empty == self.vps(p as nat).is_empty(),
    ;

    /// Whether child `p` has VP `i`.
    fn exists(&self, p: u16, i: u32) -> (exists: bool)
        requires
            self.wf(),
        ensures
            exists == self.vps(p as nat).contains_key(i as nat),
    ;

    /// Whether frame `frame` is in the run page of a VP.
    fn in_run_page(&self, frame: u64) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == exists|p: nat, i: nat|
                #![trigger self.vps(p)[i].run_page.contains(frame as nat)]
                self.vps(p).contains_key(i) && self.vps(p)[i].run_page.contains(frame as nat),
    ;

    /// VP `i` of child `p`, which is in setup and has no VP `i`: idle and active, in its reset
    /// state, with nothing pending and an empty CPUID table, with the run page of root frames
    /// `run_page`, and with `ept`, the physical address of `p`'s EPT root, which its dispatches
    /// load without the lock. Its records come from the pool: its control block, its registers,
    /// and its XSAVE area. When it fails, nothing changes, and the frames are as they were.
    fn create(&mut self, frames: &mut Frames, p: u16, i: u32, ept: u64, run_page: [u64; 2]) -> (r:
        Result<(), NoMemory>)
        requires
            old(self).wf(),
            old(frames).wf(),
            0 < p < PARTITIONS,
            i < MAX_VPS,
            old(self).phase(p as nat) == Some(Phase::Setup),
            !old(self).vps(p as nat).contains_key(i as nat),
            run_page[0] != run_page[1],
            old(self).metadata(p as nat) <= pool_of(old(frames)@, p as nat),
        ensures
            final(self).wf(),
            final(frames).wf(),
            final(frames).capacity() == old(frames).capacity(),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| q != p ==> #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| q != p ==> #[trigger] final(self).metadata(q) == old(self).metadata(q),
            match r {
                Ok(()) => {
                    &&& final(self).vps(p as nat) == old(self).vps(p as nat).insert(
                        i as nat,
                        Vp {
                            run: RunState::Idle,
                            activity: Activity::Active,
                            regs: Map::empty(),
                            events: Set::empty(),
                            cpuid: Map::empty(),
                            run_page: set![run_page[0] as nat, run_page[1] as nat],
                        },
                    )
                    &&& old(self).metadata(p as nat) <= final(self).metadata(p as nat)
                    &&& retabled(
                        old(frames)@,
                        final(frames)@,
                        p as nat,
                        old(self).metadata(p as nat),
                        final(self).metadata(p as nat),
                    )
                },
                Err(_) => {
                    &&& final(self).vps(p as nat) == old(self).vps(p as nat)
                    &&& final(self).metadata(p as nat) == old(self).metadata(p as nat)
                    &&& final(frames)@ == old(frames)@
                },
            },
    ;

    /// Deletes VP `i` of child `p` unless a dispatch runs it, and returns its records to the pool.
    /// A VP of a child in setup never runs; a dispatch that only checks a finalized child's VP
    /// holds it briefly, and the deletion waits for it. If the VP runs, nothing changes.
    fn delete(&mut self, frames: &mut Frames, p: u16, i: u32) -> (r: Result<(), Running>)
        requires
            old(self).wf(),
            old(frames).wf(),
            0 < p < PARTITIONS,
            old(self).vps(p as nat).contains_key(i as nat),
            old(self).metadata(p as nat) <= pool_of(old(frames)@, p as nat),
        ensures
            final(self).wf(),
            final(frames).wf(),
            final(frames).capacity() == old(frames).capacity(),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| q != p ==> #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| q != p ==> #[trigger] final(self).metadata(q) == old(self).metadata(q),
            match r {
                Ok(()) => {
                    &&& final(self).vps(p as nat) == old(self).vps(p as nat).remove(i as nat)
                    &&& final(self).metadata(p as nat) <= old(self).metadata(p as nat)
                    &&& final(self).vps(p as nat).is_empty() ==> final(self).metadata(
                        p as nat,
                    ).is_empty()
                    &&& retabled(
                        old(frames)@,
                        final(frames)@,
                        p as nat,
                        old(self).metadata(p as nat),
                        final(self).metadata(p as nat),
                    )
                },
                Err(_) => {
                    &&& old(self).phase(p as nat) == Some(Phase::Finalized)
                    &&& final(self).vps(p as nat) == old(self).vps(p as nat)
                    &&& final(self).metadata(p as nat) == old(self).metadata(p as nat)
                    &&& final(frames)@ == old(frames)@
                },
            },
    ;
}

} // verus!
