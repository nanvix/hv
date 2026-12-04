// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's frames at run time (§4.5): the frame table once hv has booted, the pool of frames that the
//! root deposits for hv's metadata, and the changes that hypercalls make to them.
//!
//! Children's metadata comes only from the pool; hv's own memory, the boot pool, backs hv's heap.
//! The pool's free frames are a stack with a fixed capacity, which hv allocates at boot, and a
//! count of the frames in use: returning a frame to the stack can't overflow it.
//!
//! The pool zeroes every frame that returns to it, and every frame that the root withdraws, so no
//! metadata outlives its use and every withdrawn page is zero, a deposited page that hv never used
//! included. A withdrawal comes after the deposit's invalidation and drain, so no write through a
//! stale translation can land after the zeroing. A frame that hv takes for metadata isn't zeroed
//! here: whoever takes it clears what it uses.

use alloc::vec;
use alloc::vec::Vec;
use hv_paging::mem::{DirectMem, TableMem};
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
    /// hv's direct map, through which the pool zeroes its frames.
    memory: DirectMem,
    /// The number of frames of each other class of the census: hv's and the reserved ones,
    /// which never change at run time, the root's, and the shared ones.
    hv: u64,
    reserved: u64,
    root: u64,
    shared: u64,
}

/// How many frames each owner holds: the table's frames, and the classes that they fall in,
/// which add up to them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Census {
    /// The frames below the platform's physical-address limit, which the table covers.
    pub frames: u64,
    /// hv's memory, and the MMIO that it keeps from the root.
    pub hv: u64,
    /// The root's RAM that no child maps.
    pub root: u64,
    /// The root's RAM that a child also maps: none once no child maps a frame.
    pub shared: u64,
    /// The pool frames that hold no metadata.
    pub pool_free: u64,
    /// The pool frames that hold metadata.
    pub pool_used: u64,
    /// Firmware memory and MMIO that the root may access, and frames without memory.
    pub reserved: u64,
}

/// By default, the pool can hold a 64th of the root's RAM (`HvMemory::deposit_limit`).
pub const DEFAULT_SHARE: u64 = 64;

/// The size of the pool that hv starts run time with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolSize {
    /// The frames that the pool can hold.
    pub capacity: u64,
    /// The bytes that [`Frames::new`] takes from hv's heap for the pool's free list: a frame
    /// number of 8 bytes for each frame that the pool can hold, and up to 7 bytes of padding that
    /// aligning them may take.
    pub bytes: u64,
}

/// Sizes the pool for a root with `root` frames of RAM: it can hold as many frames as
/// `deposit_limit` bytes take, BootInfo's deposit limit, up to the root's RAM, or a 64th of the
/// root's RAM if the limit is 0. hv refuses to start if the free list's bytes don't fit in what is
/// left of the boot pool, which hv's heap hands out.
pub fn pool_size(root: u64, deposit_limit: u64) -> (size: PoolSize)
    ensures
        size == spec::pool_size(root, deposit_limit),
        size.capacity <= root,
{
    let capacity = if deposit_limit == 0 {
        root / DEFAULT_SHARE
    } else if deposit_limit / 0x1000 < root {
        deposit_limit / 0x1000
    } else {
        root
    };
    PoolSize { capacity, bytes: capacity * 8 + 7 }
}

impl Frames {
    /// Starts run time with the table that hv's boot steps built, where every frame is still
    /// hv's, the root's, or reserved, and an empty pool that can hold `capacity` frames and zeroes
    /// them through `memory`. The memory holds no frame yet, and needn't reach one before the pool
    /// first zeroes a frame, when a frame is released or withdrawn: hv passes its direct map, which
    /// reaches every RAM frame once its processors run on hv's page tables. The census starts from
    /// the counts that the table keeps, without reading it.
    pub fn new(table: FrameTable, capacity: usize, memory: DirectMem) -> (frames: Frames)
        requires
            table.wf(),
            booting(table@),
            memory.inv(),
            memory.contents() == Map::<u64, Seq<u64>>::empty(),
        ensures
            frames.wf(),
            frames@ == table@,
            frames.capacity() == capacity,
    {
        let limit = table.frames();
        let hv = table.hv_count();
        let root = table.root_count();
        proof {
            proofs::lemma_count_class(table@, FrameState::Hv, limit as nat);
            proofs::lemma_count_class(table@, FrameState::Root, limit as nat);
            proofs::lemma_no_pool(table@);
            proofs::lemma_booting_census(table@, limit as nat);
        }
        Frames {
            table,
            free: vec![0; capacity],
            top: 0,
            used: 0,
            memory,
            hv,
            reserved: limit - hv - root,
            root,
            shared: 0,
        }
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

    /// The census of the frames, which takes constant time: each operation keeps its counts.
    pub fn census(&self) -> (census: Census)
        requires
            self.wf(),
        ensures
            spec::counts(self@, census),
            census.frames == census.hv + census.root + census.shared + census.pool_free
                + census.pool_used + census.reserved,
    {
        proof {
            proofs::lemma_census(self@, self.spec_frames());
        }
        Census {
            frames: self.table.frames(),
            hv: self.hv,
            root: self.root,
            shared: self.shared,
            pool_free: self.top as u64,
            pool_used: self.used as u64,
            reserved: self.reserved,
        }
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
        proof {
            proofs::lemma_room(before, frame as nat);
        }
        self.table.set(frame, Owner::Pool { user: None });
        self.free[self.top] = frame;
        self.top += 1;
        self.root -= 1;
        proof {
            proofs::lemma_pushed(before, *self, frame);
            proofs::lemma_recounted(before, *self, frame as nat, FrameState::HvPool { user: None });
        }
        Ok(())
    }

    /// Withdraws a free pool frame, which hv chooses, zeroes it, and returns it to the root (§4.5).
    /// Fails, changing nothing, with `Invalid` if the pool has no free frame.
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
        proof {
            proofs::lemma_top_free(before);
            proofs::lemma_room(before, frame as nat);
        }
        zero(&mut self.memory, frame);
        self.table.set(frame, Owner::Root);
        self.root += 1;
        proof {
            proofs::lemma_popped(before, *self, frame, FrameState::Root);
            proofs::lemma_recounted(before, *self, frame as nat, FrameState::Root);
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
            proofs::lemma_recounted(
                before,
                *self,
                frame as nat,
                FrameState::HvPool { user: Some(user as nat) },
            );
        }
        Ok(frame)
    }

    /// Returns pool frame `frame`, which holds metadata of partition `user`, to the free pool, and
    /// zeroes it: the metadata is gone, or `user` is being deleted. Fails, changing nothing, unless
    /// the frame holds metadata of `user`.
    ///
    /// Nothing can still write the frame: the caller has ended every hardware write to it, for
    /// example with a VMCLEAR of a VMCS on the CPU that last loaded it, so that no write-back
    /// lands after the zeroing. A processor may still read a table in it through stale
    /// translations until the caller invalidates them: it reads each entry as it was or as zero,
    /// which is not present, so such a walk at worst faults on a translation that the caller
    /// already removed. hv doesn't enable EPT accessed and dirty flags, so the walk only reads.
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
        zero(&mut self.memory, frame);
        self.free[self.top] = frame;
        self.top += 1;
        self.used -= 1;
        proof {
            proofs::lemma_pushed(before, *self, frame);
            proofs::lemma_recounted(before, *self, frame as nat, FrameState::HvPool { user: None });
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
        proof {
            proofs::lemma_room(before, frame as nat);
        }
        self.table.set(frame, to);
        match from {
            Owner::Root => self.root -= 1,
            _ => self.shared -= 1,
        }
        match to {
            Owner::Root => self.root += 1,
            _ => self.shared += 1,
        }
        proof {
            proofs::lemma_changed(before, *self, frame, to@);
            proofs::lemma_recounted(before, *self, frame as nat, to@);
        }
        Ok(())
    }
}

/// Writes zeros over frame `frame` through `memory`, which takes the frame as a table, clears its
/// 512 entries with one 8-byte store each, and gives it up again.
fn zero(memory: &mut DirectMem, frame: u64)
    requires
        old(memory).inv(),
        old(memory).contents() == Map::<u64, Seq<u64>>::empty(),
    ensures
        final(memory).inv(),
        final(memory).contents() == Map::<u64, Seq<u64>>::empty(),
{
    let address = frame << 12u64;
    proof {
        proofs::lemma_page(frame);
    }
    memory.adopt(address);
    let mut index = 0;
    while index < 512
        invariant
            memory.inv(),
            memory.contents().contains_key(address),
            memory.contents().remove(address) =~= Map::<u64, Seq<u64>>::empty(),
        decreases 512 - index,
    {
        memory.write(address, index, 0);
        index += 1;
    }
    memory.forget(address);
}

} // verus!
