// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The children's VPs (§4.4): the directory through which hv finds a child and its VPs without the
//! lock that serializes the partition, memory, and VP calls, since DispatchVp doesn't take it.
//!
//! The directory has an entry per slot of the partition table, which hv allocates at boot and
//! never frees: the phase of the child in the slot, and a run-owner word per VP. A dispatch reads
//! them, and a VP of a child in setup never runs. The partition calls keep the phases in step with
//! the table, under the lock (docs/architecture/hypercall-interface.md).

#[cfg(verus_only)]
use hv_mm::table::PARTITIONS;
#[cfg(verus_only)]
use hv_spec::state::Phase;
use vstd::prelude::*;

#[cfg(test)]
pub mod mock;

verus! {

/// The VP directory.
pub trait Vps: Sized {
    /// The phase of the child in slot `p`, as a dispatch reads it, or `None` if the slot holds no
    /// child.
    spec fn phase(&self, p: nat) -> Option<Phase>;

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
    ;

    /// Child `p` is gone, and its slot holds no child.
    fn close(&mut self, p: u16)
        requires
            old(self).wf(),
            old(self).phase(p as nat) is Some,
        ensures
            final(self).wf(),
            final(self).phase(p as nat) is None,
            forall|q: nat| q != p ==> #[trigger] final(self).phase(q) == old(self).phase(q),
    ;
}

} // verus!
