// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::Frame;
use hv_spec::state::FrameState;
use vstd::prelude::*;
use vstd::set_lib::lemma_set_disjoint_lens;

use super::spec::*;
use super::*;
use crate::table::build::spec::booting;

verus! {

/// The counting lemma: giving frame `f` owner `st` adds `f` to the free or used pool frames, if
/// `st` is such a frame, removes it from the others, and leaves every other frame as it was. So
/// each count changes by one at most.
pub proof fn lemma_pool_sets(m: Map<Frame, FrameState>, f: Frame, st: FrameState)
    requires
        m.contains_key(f),
    ensures
        free(m.insert(f, st)) == if st == (FrameState::HvPool { user: None }) {
            free(m).insert(f)
        } else {
            free(m).remove(f)
        },
        used(m.insert(f, st)) == if st is HvPool && st->user is Some {
            used(m).insert(f)
        } else {
            used(m).remove(f)
        },
{
    let after = m.insert(f, st);
    assert(after.dom() =~= m.dom());
    if st == (FrameState::HvPool { user: None }) {
        assert(free(after) =~= free(m).insert(f));
    } else {
        assert(free(after) =~= free(m).remove(f));
    }
    if st is HvPool && st->user is Some {
        assert(used(after) =~= used(m).insert(f));
    } else {
        assert(used(after) =~= used(m).remove(f));
    }
}

/// Conservation of the pool: its frames are the free ones and those in use, never both, and it
/// holds at most as many as its capacity.
pub proof fn lemma_pool_conserved(frames: Frames)
    requires
        frames.wf(),
    ensures
        pool(frames@) == free(frames@) + used(frames@),
        free(frames@).disjoint(used(frames@)),
        pool(frames@).len() == free(frames@).len() + used(frames@).len(),
        pool(frames@).len() <= frames.capacity(),
{
    assert(pool(frames@) =~= free(frames@) + used(frames@));
    lemma_set_disjoint_lens(free(frames@), used(frames@));
}

/// A table at boot has no pool frames.
pub(super) proof fn lemma_no_pool(m: Map<Frame, FrameState>)
    requires
        booting(m),
    ensures
        free(m).len() == 0,
        used(m).len() == 0,
{
    assert(free(m) =~= Set::empty());
    assert(used(m) =~= Set::empty());
}

/// A frame in use means that the count of used frames is positive.
pub(super) proof fn lemma_in_use(frames: Frames, f: Frame)
    requires
        frames.inv(),
        frames@.contains_key(f),
        frames@[f] is HvPool,
        frames@[f]->user is Some,
    ensures
        frames.used > 0,
{
    assert(used(frames@).contains(f));
}

/// Pushing `frame`, which wasn't free, on the stack as a free frame keeps the invariant: the frame
/// joins the free frames, and leaves the used ones if it was one.
pub(super) proof fn lemma_pushed(before: Frames, after: Frames, frame: u64)
    requires
        before.inv(),
        after.table.wf(),
        before@.contains_key(frame as nat),
        before@[frame as nat] != (FrameState::HvPool { user: None }),
        after@ == before@.insert(frame as nat, FrameState::HvPool { user: None }),
        before.top < before.free@.len(),
        after.free@ == before.free@.update(before.top as int, frame),
        after.top == before.top + 1,
        after.used + (if before@[frame as nat] is HvPool {
            1int
        } else {
            0
        }) == before.used,
        after.top + after.used <= after.free@.len(),
    ensures
        after.inv(),
{
    lemma_pool_sets(before@, frame as nat, FrameState::HvPool { user: None });
    assert forall|i: int| 0 <= i < after.top implies free(after@).contains(
        #[trigger] after.free@[i] as nat,
    ) by {
        if i < before.top {
            assert(after.free@[i] == before.free@[i]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < after.top implies #[trigger] after.free@[i]
        != #[trigger] after.free@[j] by {
        if j == before.top {
            assert(free(before@).contains(before.free@[i] as nat));
        }
    }
}

/// Popping the stack's top frame, which is free, and giving it owner `to`, which isn't, keeps
/// the invariant: the frame leaves the free frames, and joins the used ones if `to` is one.
pub(super) proof fn lemma_popped(before: Frames, after: Frames, frame: u64, to: FrameState)
    requires
        before.inv(),
        after.table.wf(),
        0 < before.top,
        frame == before.free@[before.top - 1],
        to != (FrameState::HvPool { user: None }),
        after@ == before@.insert(frame as nat, to),
        after.free@ == before.free@,
        after.top == before.top - 1,
        after.used == before.used + (if to is HvPool {
            1int
        } else {
            0
        }),
    ensures
        after.inv(),
        free(before@).contains(frame as nat),
{
    lemma_pool_sets(before@, frame as nat, to);
    assert forall|i: int| 0 <= i < after.top implies free(after@).contains(
        #[trigger] after.free@[i] as nat,
    ) by {
        assert(before.free@[i] != before.free@[before.top - 1]);
    }
}

/// Moving a frame between the root's and shared frames leaves the pool as it was.
pub(super) proof fn lemma_changed(before: Frames, after: Frames, frame: u64, to: FrameState)
    requires
        before.inv(),
        after.table.wf(),
        before@.contains_key(frame as nat),
        !(before@[frame as nat] is HvPool),
        !(to is HvPool),
        after@ == before@.insert(frame as nat, to),
        after.free@ == before.free@,
        after.top == before.top,
        after.used == before.used,
    ensures
        after.inv(),
{
    lemma_pool_sets(before@, frame as nat, to);
    assert(free(after@) =~= free(before@));
    assert(used(after@) =~= used(before@));
}

/// A frame's address is page aligned.
pub(super) proof fn lemma_page(frame: u64)
    ensures
        (frame << 12u64) % 0x1000 == 0,
{
    assert((frame << 12u64) % 0x1000 == 0) by (bit_vector);
}

} // verus!
