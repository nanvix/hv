// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's frames at run time (§4.5): the frame table once hv has booted, the pool of frames that the
//! root deposits for hv's metadata, and the changes that hypercalls make to them.
//!
//! Children's metadata comes only from the pool; hv's own memory, the boot pool, backs hv's heap.
//! The pool's free frames are a stack with a fixed capacity, which hv allocates at boot, and a
//! count of the frames in use: returning a frame to the stack can't overflow it.

use alloc::vec;
use alloc::vec::Vec;
use vstd::prelude::*;

use crate::table::{Error, FrameTable, Owner};
#[cfg(verus_only)]
use crate::table::{PARTITIONS, build::spec::booting};
#[cfg(verus_only)]
use hv_spec::state::FrameState;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod refinement;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The frame table at run time, when frames move among the root, its children, and hv's pool.
pub struct Frames {
    table: FrameTable,
    /// The free pool frames are `free[..top]`; the stack has room for every frame the pool holds.
    free: Vec<u64>,
    top: usize,
    /// The number of pool frames that hold metadata.
    used: usize,
}

impl Frames {
    /// Starts run time with the table that hv's boot steps built, where every frame is still
    /// hv's, the root's, or reserved, and an empty pool that can hold `capacity` frames.
    pub fn new(table: FrameTable, capacity: usize) -> (frames: Frames)
        requires
            table.wf(),
            booting(table@),
        ensures
            frames.wf(),
            frames@ == table@,
            frames.capacity() == capacity,
    {
        let frames = Frames { table, free: vec![0; capacity], top: 0, used: 0 };
        proof {
            proofs::lemma_no_pool(frames@);
        }
        frames
    }

    /// The frame table, to look up owners.
    pub fn table(&self) -> (table: &FrameTable)
        requires
            self.wf(),
        ensures
            table.wf(),
            table@ == self@,
    {
        &self.table
    }

    /// The number of free pool frames.
    pub fn free_len(&self) -> (n: usize)
        requires
            self.wf(),
        ensures
            n == spec::free(self@).len(),
    {
        self.top
    }

    /// The number of pool frames that hold metadata.
    pub fn used_len(&self) -> (n: usize)
        requires
            self.wf(),
        ensures
            n == spec::used(self@).len(),
    {
        self.used
    }

    /// Shares root frame `frame` with child `child`, as a map hypercall does (§4.5). Fails,
    /// changing nothing, unless the frame is the root's.
    pub fn share(&mut self, frame: u64, child: u16) -> (result: Result<(), Error>)
        requires
            old(self).wf(),
            0 < child < PARTITIONS,
        ensures
            final(self).wf(),
            final(self).capacity() == old(self).capacity(),
            spec::stable(old(self)@, final(self)@),
            spec::moved(
                old(self)@,
                final(self)@,
                frame as nat,
                FrameState::Root,
                FrameState::Shared { child: child as nat },
                result,
            ),
    {
        self.change(frame, Owner::Root, Owner::Shared { child })
    }

    /// Returns `frame`, shared with child `child`, to the root alone, as an unmap hypercall does
    /// once no translation to the frame remains (§4.5). Fails, changing nothing, unless the frame
    /// is shared with `child`.
    pub fn unshare(&mut self, frame: u64, child: u16) -> (result: Result<(), Error>)
        requires
            old(self).wf(),
            child < PARTITIONS,
        ensures
            final(self).wf(),
            final(self).capacity() == old(self).capacity(),
            spec::stable(old(self)@, final(self)@),
            spec::moved(
                old(self)@,
                final(self)@,
                frame as nat,
                FrameState::Shared { child: child as nat },
                FrameState::Root,
                result,
            ),
    {
        self.change(frame, Owner::Shared { child }, Owner::Root)
    }

    /// Deposits root frame `frame` into hv's pool as a free frame (§4.5), once hv has removed it
    /// from the root's address space and device domains. Fails, changing nothing, with `Invalid`
    /// unless the frame is the root's, and with `InsufficientMemory` if the pool is full.
    pub fn deposit(&mut self, frame: u64) -> (result: Result<(), Error>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).capacity() == old(self).capacity(),
            spec::stable(old(self)@, final(self)@),
            spec::deposited(old(self)@, final(self)@, frame as nat, old(self).capacity(), result),
    {
        if !self.table.has(frame, Owner::Root) {
            return Err(Error::Invalid);
        }
        proof {
            proofs::lemma_pool_conserved(*self);
        }
        if self.top + self.used == self.free.len() {
            return Err(Error::InsufficientMemory);
        }
        let ghost before = *self;
        self.table.set(frame, Owner::Pool { user: None });
        self.free[self.top] = frame;
        self.top += 1;
        proof {
            proofs::lemma_pushed(before, *self, frame);
        }
        Ok(())
    }

    /// Withdraws a free pool frame, which hv chooses, and returns it to the root (§4.5). Fails,
    /// changing nothing, with `Invalid` if the pool has no free frame.
    pub fn withdraw(&mut self) -> (result: Result<u64, Error>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).capacity() == old(self).capacity(),
            spec::stable(old(self)@, final(self)@),
            spec::popped(old(self)@, final(self)@, FrameState::Root, Error::Invalid, result),
    {
        if self.top == 0 {
            return Err(Error::Invalid);
        }
        let ghost before = *self;
        self.top -= 1;
        let frame = self.free[self.top];
        self.table.set(frame, Owner::Root);
        proof {
            proofs::lemma_popped(before, *self, frame, FrameState::Root);
        }
        Ok(frame)
    }

    /// Takes a free pool frame for metadata of partition `user`, as a hypercall on `user` needs it.
    /// Fails, changing nothing, with `InsufficientMemory` if the pool has no free frame: the root
    /// deposits more and retries the call, which works while the pool is below its capacity.
    pub fn take(&mut self, user: u16) -> (result: Result<u64, Error>)
        requires
            old(self).wf(),
            user < PARTITIONS,
        ensures
            final(self).wf(),
            final(self).capacity() == old(self).capacity(),
            spec::stable(old(self)@, final(self)@),
            spec::popped(
                old(self)@,
                final(self)@,
                FrameState::HvPool { user: Some(user as nat) },
                Error::InsufficientMemory,
                result,
            ),
    {
        if self.top == 0 {
            return Err(Error::InsufficientMemory);
        }
        let ghost before = *self;
        self.top -= 1;
        let frame = self.free[self.top];
        self.table.set(frame, Owner::Pool { user: Some(user) });
        self.used += 1;
        proof {
            proofs::lemma_popped(
                before,
                *self,
                frame,
                FrameState::HvPool { user: Some(user as nat) },
            );
        }
        Ok(frame)
    }

    /// Returns pool frame `frame`, which holds metadata of partition `user`, to the free pool: the
    /// metadata is gone, or `user` is being deleted. Fails, changing nothing, unless the frame
    /// holds metadata of `user`.
    pub fn release(&mut self, frame: u64, user: u16) -> (result: Result<(), Error>)
        requires
            old(self).wf(),
            user < PARTITIONS,
        ensures
            final(self).wf(),
            final(self).capacity() == old(self).capacity(),
            spec::stable(old(self)@, final(self)@),
            spec::moved(
                old(self)@,
                final(self)@,
                frame as nat,
                FrameState::HvPool { user: Some(user as nat) },
                FrameState::HvPool { user: None },
                result,
            ),
    {
        if !self.table.has(frame, Owner::Pool { user: Some(user) }) {
            return Err(Error::Invalid);
        }
        let ghost before = *self;
        proof {
            proofs::lemma_in_use(before, frame as nat);
        }
        self.table.set(frame, Owner::Pool { user: None });
        self.free[self.top] = frame;
        self.top += 1;
        self.used -= 1;
        proof {
            proofs::lemma_pushed(before, *self, frame);
        }
        Ok(())
    }

    /// Gives `frame` owner `to` if its owner is `from`, and fails otherwise: a change between root
    /// and shared frames, which leaves the pool alone.
    fn change(&mut self, frame: u64, from: Owner, to: Owner) -> (result: Result<(), Error>)
        requires
            old(self).wf(),
            from.wf(),
            to.wf(),
            from@ is Root || from@ is Shared,
            to@ is Root || to@ is Shared,
        ensures
            final(self).wf(),
            final(self).capacity() == old(self).capacity(),
            spec::stable(old(self)@, final(self)@),
            spec::moved(old(self)@, final(self)@, frame as nat, from@, to@, result),
    {
        if !self.table.has(frame, from) {
            return Err(Error::Invalid);
        }
        let ghost before = *self;
        self.table.set(frame, to);
        proof {
            proofs::lemma_changed(before, *self, frame, to@);
        }
        Ok(())
    }
}

} // verus!
