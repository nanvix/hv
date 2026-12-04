// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Refinement against hv-spec: each operation on [`Frames`] makes, on the frame map, the change of
//! the hv-spec transition it implements, and fails only where that transition may fail.
//!
//! The abstraction is the frame map itself: hv's frames refine a state `s` when their view is
//! `s.frames`. Each lemma takes such a state before the operation and shows that the frames after
//! it are the frames of the state after the transition.

use hv_spec::env;
use hv_spec::hypercall::Rep;
use hv_spec::hypercall::memory;
use hv_spec::hypercall::partition::{delete, released};
use hv_spec::hypercall::rep::rep_valid;
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::*;
use hv_spec::system::init;
use vstd::prelude::*;

use super::spec::*;
use crate::table::Error;
use crate::table::build::spec::booting;

verus! {

/// The table hv builds at boot holds what hv-spec's initial states allow: only hv's, root, and
/// reserved frames. So `Frames::new` starts from an initial state's frames.
pub proof fn lemma_boot(s: State)
    requires
        init(s),
    ensures
        booting(s.frames),
{
}

/// The other direction: what `init` asks of a state's frames is exactly `booting`, which the table
/// that `FrameTable::from_platform` builds meets. So that table can be an initial state's frames.
pub proof fn lemma_initial(s: State)
    requires
        booting(s.frames),
    ensures
        forall|f: Frame| #[trigger]
            s.frames.contains_key(f) ==> s.frames[f] is Hv || s.frames[f] is Root
                || s.frames[f] is Reserved,
{
}

/// Sharing implements the frame change of a map rep: guest frame `g` of child `p` to frame `f`.
/// A share fails only on a frame that isn't the root's, where the rep isn't valid either.
pub proof fn lemma_share(
    s: State,
    p: PartitionId,
    g: Gfn,
    f: Frame,
    perms: Perms,
    after: Map<Frame, FrameState>,
    result: Result<(), Error>,
)
    requires
        moved(s.frames, after, f, FrameState::Root, FrameState::Shared { child: p }, result),
    ensures
        result is Ok ==> after == memory::map(s, p, g, f, perms).frames,
        result is Err ==> after == s.frames && !memory::map_valid(s, p, g, f, perms),
{
}

/// Unsharing implements the frame change of an unmap rep: guest frame `g` of child `p`, whose
/// frame the invariant says is shared with `p`. So the unshare of that frame succeeds.
pub proof fn lemma_unshare(
    s: State,
    p: PartitionId,
    g: Gfn,
    after: Map<Frame, FrameState>,
    result: Result<(), Error>,
)
    requires
        inv(s),
        memory::unmap_valid(s, p, g),
        moved(
            s.frames,
            after,
            s.aspace(p)[g].frame,
            FrameState::Shared { child: p },
            FrameState::Root,
            result,
        ),
    ensures
        result is Ok,
        after == memory::unmap(s, p, g).frames,
{
}

/// Depositing implements the frame change of a deposit rep. A deposit fails with `Invalid` only
/// when the rep isn't valid, and with `InsufficientMemory` only on a root frame when the pool
/// holds `capacity` frames: for lack of memory, which hv-spec allows for a valid deposit rep.
pub proof fn lemma_deposit(
    s: State,
    f: Frame,
    capacity: nat,
    after: Map<Frame, FrameState>,
    result: Result<(), Error>,
)
    requires
        deposited(s.frames, after, f, capacity, result),
    ensures
        result is Ok ==> after == memory::deposit(s, f).frames,
        result is Err ==> after == s.frames,
        result == Err::<(), Error>(Error::Invalid) ==> !memory::deposit_valid(s, f),
{
}

/// Withdrawing implements the frame change of a withdraw rep, for the frame that hv picks, and
/// that frame is a valid output of the withdraw rep. A withdrawal fails only when the withdraw rep
/// isn't valid, since no free pool frame is left.
pub proof fn lemma_withdraw(s: State, after: Map<Frame, FrameState>, result: Result<u64, Error>)
    requires
        popped(s.frames, after, FrameState::Root, Error::Invalid, result),
    ensures
        match result {
            Ok(f) => {
                &&& memory::withdraw_valid(s, f as nat)
                &&& after == memory::withdraw(s, f as nat).frames
            },
            Err(_) => {
                &&& after == s.frames
                &&& !rep_valid(s, Rep::Withdraw)
            },
        },
{
    if result is Err {
        assert forall|f: Frame| !memory::withdraw_valid(s, f) by {
            if memory::withdraw_valid(s, f) {
                assert(free(s.frames).contains(f));
            }
        }
    }
}

/// Taking a pool frame for metadata of live partition `p` is hv-spec's `pool_take` step, for the
/// frame that hv picks.
pub proof fn lemma_take(
    s: State,
    p: PartitionId,
    after: Map<Frame, FrameState>,
    result: Result<u64, Error>,
)
    requires
        s.partitions.contains_key(p),
        popped(
            s.frames,
            after,
            FrameState::HvPool { user: Some(p) },
            Error::InsufficientMemory,
            result,
        ),
    ensures
        match result {
            Ok(f) => env::pool_take(s, State { frames: after, ..s }, p, f as nat),
            Err(_) => after == s.frames,
        },
{
}

/// Releasing a metadata frame of partition `p` is hv-spec's `pool_release` step.
pub proof fn lemma_release(
    s: State,
    f: Frame,
    p: PartitionId,
    after: Map<Frame, FrameState>,
    result: Result<(), Error>,
)
    requires
        moved(
            s.frames,
            after,
            f,
            FrameState::HvPool { user: Some(p) },
            FrameState::HvPool { user: None },
            result,
        ),
    ensures
        result is Ok ==> env::pool_release(s, State { frames: after, ..s }, f),
        result is Err ==> after == s.frames,
{
}

/// The frames of `s` once those in `done` are released from child `p`: the ones that hold `p`'s
/// metadata are free pool frames again. A child goes only once it maps nothing, so no frame is
/// shared with it by then: unmapping returned those to the root first.
pub open spec fn released_in(s: State, p: PartitionId, done: Set<Frame>) -> Map<Frame, FrameState> {
    Map::new(
        s.frames.dom(),
        |f: Frame|
            if done.contains(f) {
                released(s.frames[f], p)
            } else {
                s.frames[f]
            },
    )
}

/// Deleting child `p` returns its metadata frames to the pool one at a time (§4.5's teardown):
/// releasing frame `f` of `p` from `released_in(s, p, done)` succeeds, and releases `f` too.
pub proof fn lemma_release_frame(
    s: State,
    p: PartitionId,
    done: Set<Frame>,
    f: Frame,
    after: Map<Frame, FrameState>,
    result: Result<(), Error>,
)
    requires
        s.frames.contains_key(f),
        !done.contains(f),
        moved(released_in(s, p, done), after, f, s.frames[f], released(s.frames[f], p), result),
    ensures
        result is Ok,
        after == released_in(s, p, done.insert(f)),
{
    assert(after =~= released_in(s, p, done.insert(f)));
}

/// Once the frames that `p`'s deletion changes are all released, the frames are those after
/// hv-spec deletes child `p`.
pub proof fn lemma_released_all(s: State, p: PartitionId, done: Set<Frame>)
    requires
        forall|f: Frame|
            s.frames.contains_key(f) && !done.contains(f) ==> #[trigger] released(s.frames[f], p)
                == s.frames[f],
    ensures
        released_in(s, p, done) == delete(s, p).frames,
{
    assert(released_in(s, p, done) =~= delete(s, p).frames);
}

} // verus!
