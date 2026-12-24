// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::Frame;
use hv_spec::state::FrameState;
use vstd::prelude::*;
use vstd::set_lib::{lemma_set_disjoint_lens, range_set_properties};

use super::spec::*;
use super::*;
use crate::table::build::spec::booting;
use crate::table::scan::spec::count;
use crate::table::spec::dynamic;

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

/// A well-formed table covers no more frames than a `u64` counts, as its census does.
pub proof fn lemma_frames_bound(frames: Frames)
    requires
        frames.wf(),
    ensures
        frames@.dom().len() <= u64::MAX,
{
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

/// The census's classes split the frames of `m`, which are those below `n`: hv's, the root's,
/// the shared ones, the pool's free and used ones, and the reserved ones add up to them.
pub proof fn lemma_census(m: Map<Frame, FrameState>, n: nat)
    requires
        m.dom() == Set::<Frame>::range(0, n),
    ensures
        m.dom().len() == n,
        owned(m, FrameState::Hv).len() + owned(m, FrameState::Root).len() + shared(m).len() + free(
            m,
        ).len() + used(m).len() + owned(m, FrameState::Reserved).len() == n,
{
    broadcast use range_set_properties;

    let hv = owned(m, FrameState::Hv);
    let root = owned(m, FrameState::Root);
    let sh = shared(m);
    let fr = free(m);
    let us = used(m);
    let re = owned(m, FrameState::Reserved);
    assert(hv.disjoint(root));
    lemma_set_disjoint_lens(hv, root);
    assert((hv + root).disjoint(sh));
    lemma_set_disjoint_lens(hv + root, sh);
    assert((hv + root + sh).disjoint(fr));
    lemma_set_disjoint_lens(hv + root + sh, fr);
    assert((hv + root + sh + fr).disjoint(us));
    lemma_set_disjoint_lens(hv + root + sh + fr, us);
    assert((hv + root + sh + fr + us).disjoint(re));
    lemma_set_disjoint_lens(hv + root + sh + fr + us, re);
    assert forall|f: Frame| #[trigger] m.dom().contains(f) implies (hv + root + sh + fr + us
        + re).contains(f) by {
        match m[f] {
            FrameState::HvPool { user: Some(_) } => assert(us.contains(f)),
            _ => {},
        }
    }
    assert(hv + root + sh + fr + us + re =~= m.dom());
}

/// The frames below `k` that `m` gives owner `st` are `count` of them.
proof fn lemma_count_prefix(m: Map<Frame, FrameState>, st: FrameState, k: nat)
    ensures
        count(m, st, k) == Set::<Frame>::range(0, k).filter(|f: Frame| m[f] == st).len(),
    decreases k,
{
    broadcast use range_set_properties;

    let s = Set::<Frame>::range(0, k).filter(|f: Frame| m[f] == st);
    if k == 0 {
        assert(s =~= Set::<Frame>::empty());
    } else {
        let j = (k - 1) as nat;
        lemma_count_prefix(m, st, j);
        let r = Set::<Frame>::range(0, j).filter(|f: Frame| m[f] == st);
        if m[j] == st {
            assert(s =~= r.insert(j));
        } else {
            assert(s =~= r);
        }
    }
}

/// The frames that `m`, whose frames are those below `n`, gives owner `st` are as many as the
/// table's count says.
pub(super) proof fn lemma_count_class(m: Map<Frame, FrameState>, st: FrameState, n: nat)
    requires
        m.dom() == Set::<Frame>::range(0, n),
    ensures
        count(m, st, n) == owned(m, st).len(),
{
    lemma_count_prefix(m, st, n);
    assert(owned(m, st) =~= Set::<Frame>::range(0, n).filter(|f: Frame| m[f] == st));
}

/// A table at boot has no shared and no pool frames, so hv's, the root's, and the reserved
/// frames add up to its frames.
pub(super) proof fn lemma_booting_census(m: Map<Frame, FrameState>, n: nat)
    requires
        booting(m),
        m.dom() == Set::<Frame>::range(0, n),
    ensures
        shared(m).len() == 0,
        owned(m, FrameState::Hv).len() + owned(m, FrameState::Root).len() + owned(
            m,
            FrameState::Reserved,
        ).len() == n,
{
    lemma_no_pool(m);
    assert(shared(m) =~= Set::<Frame>::empty());
    lemma_census(m, n);
}

/// A set that holds `x` isn't empty.
proof fn lemma_holds(s: Set<Frame>, x: Frame)
    requires
        s.contains(x),
    ensures
        s.len() >= 1,
{
    assert(s.remove(x).len() == s.len() - 1);
}

/// The census's counters have room for frame `f` to change class: the class that it leaves
/// holds it, so its counter is positive, and every other class has fewer frames than the table,
/// whose frames a `u64` counts.
pub(super) proof fn lemma_room(frames: Frames, f: Frame)
    requires
        frames.wf(),
        frames@.contains_key(f),
    ensures
        frames@[f] is Root ==> frames.root >= 1,
        frames@[f] is Shared ==> frames.shared >= 1,
        !(frames@[f] is Root) ==> frames.root < u64::MAX,
        !(frames@[f] is Shared) ==> frames.shared < u64::MAX,
{
    let m = frames@;
    lemma_census(m, frames.spec_frames());
    match m[f] {
        FrameState::Hv => lemma_holds(owned(m, FrameState::Hv), f),
        FrameState::Root => lemma_holds(owned(m, FrameState::Root), f),
        FrameState::Shared { .. } => lemma_holds(shared(m), f),
        FrameState::HvPool { user: None } => lemma_holds(free(m), f),
        FrameState::HvPool { user: Some(_) } => lemma_holds(used(m), f),
        FrameState::Reserved => lemma_holds(owned(m, FrameState::Reserved), f),
    }
}

/// The frame on top of the stack is free.
pub(super) proof fn lemma_top_free(frames: Frames)
    requires
        frames.inv(),
        frames.top > 0,
    ensures
        frames@.contains_key(frames.free@[frames.top - 1] as nat),
        frames@[frames.free@[frames.top - 1] as nat] == (FrameState::HvPool { user: None }),
{
    assert(free(frames@).contains(frames.free@[frames.top - 1] as nat));
}

/// Giving frame `f` owner `st`, where its owner and `st` are run-time owners, keeps hv's and the
/// reserved frames, and moves `f` into the root's or the shared frames, or out of them, as their
/// counters do.
pub(super) proof fn lemma_recounted(before: Frames, after: Frames, f: Frame, st: FrameState)
    requires
        before.counted(),
        before@.contains_key(f),
        dynamic(before@[f]),
        dynamic(st),
        after@ == before@.insert(f, st),
        after.spec_frames() == before.spec_frames(),
        after.hv == before.hv,
        after.reserved == before.reserved,
        after.root == before.root + (if st is Root {
            1int
        } else {
            0
        }) - (if before@[f] is Root {
            1int
        } else {
            0
        }),
        after.shared == before.shared + (if st is Shared {
            1int
        } else {
            0
        }) - (if before@[f] is Shared {
            1int
        } else {
            0
        }),
    ensures
        after.counted(),
{
    let m = before@;
    let n = after@;
    let root = owned(m, FrameState::Root);
    assert(owned(n, FrameState::Hv) =~= owned(m, FrameState::Hv));
    assert(owned(n, FrameState::Reserved) =~= owned(m, FrameState::Reserved));
    if st is Root && !(m[f] is Root) {
        assert(owned(n, FrameState::Root) =~= root.insert(f));
    } else if !(st is Root) && m[f] is Root {
        assert(owned(n, FrameState::Root) =~= root.remove(f));
    } else {
        assert(owned(n, FrameState::Root) =~= root);
    }
    if st is Shared && !(m[f] is Shared) {
        assert(shared(n) =~= shared(m).insert(f));
    } else if !(st is Shared) && m[f] is Shared {
        assert(shared(n) =~= shared(m).remove(f));
    } else {
        assert(shared(n) =~= shared(m));
    }
}

} // verus!
