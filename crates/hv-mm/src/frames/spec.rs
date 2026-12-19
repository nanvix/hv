// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::Frame;
use hv_spec::state::FrameState;
use vstd::prelude::*;

use super::*;
use crate::table::Error;
use crate::table::spec::dynamic;

verus! {

/// The free pool frames of `m`.
pub open spec fn free(m: Map<Frame, FrameState>) -> Set<Frame> {
    m.dom().filter(|f: Frame| m[f] == (FrameState::HvPool { user: None }))
}

/// The pool frames of `m` that hold metadata.
pub open spec fn used(m: Map<Frame, FrameState>) -> Set<Frame> {
    m.dom().filter(|f: Frame| m[f] is HvPool && m[f]->user is Some)
}

/// The pool frames of `m`: hv's frames that the root deposited.
pub open spec fn pool(m: Map<Frame, FrameState>) -> Set<Frame> {
    m.dom().filter(|f: Frame| m[f] is HvPool)
}

/// The frames of `m` that have owner `st`.
pub open spec fn owned(m: Map<Frame, FrameState>, st: FrameState) -> Set<Frame> {
    m.dom().filter(|f: Frame| m[f] == st)
}

/// The root's frames of `m` that a child also maps.
pub open spec fn shared(m: Map<Frame, FrameState>) -> Set<Frame> {
    m.dom().filter(|f: Frame| m[f] is Shared)
}

/// `census` counts the frames of `m` by class.
pub open spec fn counts(m: Map<Frame, FrameState>, census: Census) -> bool {
    &&& census.frames == m.dom().len()
    &&& census.hv == owned(m, FrameState::Hv).len()
    &&& census.root == owned(m, FrameState::Root).len()
    &&& census.shared == shared(m).len()
    &&& census.pool_free == free(m).len()
    &&& census.pool_used == used(m).len()
    &&& census.reserved == owned(m, FrameState::Reserved).len()
}

/// The size of the pool for a root with `root` frames of RAM, and BootInfo's deposit limit,
/// `deposit_limit` bytes or 0 for the default: the frames that the limit's bytes take, up to the
/// root's RAM, or a 64th of the root's RAM by default; and 8 bytes of free list for each, plus 7
/// of padding.
pub open spec fn pool_size(root: u64, deposit_limit: u64) -> PoolSize {
    let capacity = if deposit_limit == 0 {
        (root / DEFAULT_SHARE) as u64
    } else if deposit_limit / 0x1000 < root {
        (deposit_limit / 0x1000) as u64
    } else {
        root
    };
    PoolSize { capacity, bytes: (capacity * 8 + 7) as u64 }
}

/// `after` is `before` with `frame` moved from owner `from` to owner `to` when `result` is `Ok`,
/// which is exactly when `frame` has owner `from`. Otherwise the move fails with `Invalid`, and
/// changes nothing.
pub open spec fn moved(
    before: Map<Frame, FrameState>,
    after: Map<Frame, FrameState>,
    frame: Frame,
    from: FrameState,
    to: FrameState,
    result: Result<(), Error>,
) -> bool {
    let owned = before.contains_key(frame) && before[frame] == from;
    match result {
        Ok(()) => owned && after == before.insert(frame, to),
        Err(error) => !owned && error is Invalid && after == before,
    }
}

/// A deposit of `frame` into a pool that can hold `capacity` frames: `moved` from the root's frames
/// to the free pool frames, except that it fails with `InsufficientMemory`, changing nothing, when
/// the frame is the root's but the pool already holds `capacity` frames, free or in use.
pub open spec fn deposited(
    before: Map<Frame, FrameState>,
    after: Map<Frame, FrameState>,
    frame: Frame,
    capacity: nat,
    result: Result<(), Error>,
) -> bool {
    if result == Err::<(), Error>(Error::InsufficientMemory) {
        &&& before.contains_key(frame)
        &&& before[frame] is Root
        &&& pool(before).len() == capacity
        &&& after == before
    } else {
        &&& moved(before, after, frame, FrameState::Root, FrameState::HvPool { user: None }, result)
        &&& result is Ok ==> pool(before).len() < capacity
    }
}

/// `after` is `before` with a free pool frame, the one that `result` returns, moved to owner `to`.
/// Failing with `error` means that the pool has no free frame, and changes nothing.
pub open spec fn popped(
    before: Map<Frame, FrameState>,
    after: Map<Frame, FrameState>,
    to: FrameState,
    error: Error,
    result: Result<u64, Error>,
) -> bool {
    match result {
        Ok(frame) => {
            &&& free(before).contains(frame as nat)
            &&& after == before.insert(frame as nat, to)
        },
        Err(e) => e == error && after == before && free(before).len() == 0,
    }
}

/// Run time keeps the frames, and the owners of hv's and reserved frames: no frame appears or
/// vanishes, and a frame that changes owner moves among the root's, shared, and pool frames. So
/// hv never allocates reserved memory.
pub open spec fn stable(before: Map<Frame, FrameState>, after: Map<Frame, FrameState>) -> bool {
    &&& after.dom() == before.dom()
    &&& forall|f: Frame|
        #![trigger after[f]]
        after.contains_key(f) && after[f] != before[f] ==> dynamic(before[f]) && dynamic(after[f])
}

impl Frames {
    /// The invariant: the frames are those below the table's limit, the table and the pool are
    /// well formed, the memory that zeroes frames holds none between calls, and the census's
    /// counters count their classes.
    pub open spec fn wf(&self) -> bool {
        &&& self@.dom() == Set::<Frame>::range(0, self.spec_frames())
        &&& self.inv()
        &&& self.idle()
        &&& self.counted()
    }

    /// The memory that zeroes frames holds none of them.
    pub open(super) spec fn idle(&self) -> bool {
        &&& self.memory.inv()
        &&& self.memory.contents() == Map::<u64, Seq<u64>>::empty()
    }

    /// The counters of the census's classes other than the pool's, which the stack and `used`
    /// count, count their frames, which a `u64` counts.
    pub open(super) spec fn counted(&self) -> bool {
        &&& self.spec_frames() <= u64::MAX
        &&& self.hv == owned(self@, FrameState::Hv).len()
        &&& self.root == owned(self@, FrameState::Root).len()
        &&& self.shared == shared(self@).len()
        &&& self.reserved == owned(self@, FrameState::Reserved).len()
    }

    /// The number of frames.
    pub open(super) spec fn spec_frames(&self) -> nat {
        self.table.spec_frames()
    }

    /// The number of frames the pool can hold.
    pub open(super) spec fn capacity(&self) -> nat {
        self.free@.len()
    }

    /// The stack lists every free frame once, and the counts of free and used frames fit in it.
    pub open(super) spec fn inv(&self) -> bool {
        &&& self.table.wf()
        &&& self.free@.len() <= usize::MAX
        &&& self.top + self.used <= self.free@.len()
        &&& forall|i: int|
            0 <= i < self.top ==> free(self@).contains(#[trigger] self.free@[i] as nat)
        &&& forall|i: int, j: int|
            #![trigger self.free@[i], self.free@[j]]
            0 <= i < j < self.top ==> self.free@[i] != self.free@[j]
        &&& free(self@).len() == self.top
        &&& used(self@).len() == self.used
    }
}

impl View for Frames {
    type V = Map<Frame, FrameState>;

    open(super) spec fn view(&self) -> Map<Frame, FrameState> {
        self.table@
    }
}

} // verus!
