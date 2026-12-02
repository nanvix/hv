// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_mm::table::PARTITIONS;
use hv_spec::hypercall::partition::{create, finalize};
use hv_spec::hypercall::{Call, Output, output, valid};
use hv_spec::prim::*;
use hv_spec::state::State;
use hv_spec::system::init;
use vstd::prelude::*;

use super::spec::*;
use super::*;
use crate::ports::spec::{pool_of, retabled};

verus! {

/// The table that `new` builds, with every slot empty, refines the initial states with its frames
/// whose last generation is 0.
pub(super) proof fn lemma_new<A: AddressSpace>(t: Partitions<A>, s: State)
    requires
        init(s),
        t.frames.wf(),
        t.frames@ == s.frames,
        s.last_gen == 0,
        t.generation == 0,
        1 <= t.children@.len() <= PARTITIONS,
        forall|i: int| 0 <= i < t.children@.len() ==> t.children@[i] is None,
    ensures
        t.refines(s),
{
    assert forall|p: PartitionId| #[trigger] pool_of(t.frames@, p) == t.metadata(p) by {
        assert(pool_of(t.frames@, p) =~= Set::empty());
    }
    assert forall|p: PartitionId| p != ROOT implies (#[trigger] s.partitions.contains_key(p)
        <==> t.live(p)) by {
        assert(s.partitions.dom() == set![ROOT]);
    }
}

/// A table whose frames changed only in ways that hv-spec doesn't see, such as when an address
/// space that failed to be created took a frame and gave it back, refines the same state.
pub(super) proof fn lemma_frames_kept<A: AddressSpace>(
    before: Partitions<A>,
    after: Partitions<A>,
    s: State,
)
    requires
        before.refines(s),
        after.frames.wf(),
        after.frames@ == before.frames@,
        after == (Partitions { frames: after.frames, ..before }),
    ensures
        after.refines(s),
{
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies s.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] s.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(after.live(q) == before.live(q));
    }
}

/// A new child in a free slot makes the table refine the state after CreatePartition, once the
/// pool frame of its root table is counted, and its identifier is unused.
pub(super) proof fn lemma_create<A: AddressSpace>(
    before: Partitions<A>,
    after: Partitions<A>,
    pre: State,
    id: PartitionId,
)
    requires
        before.refines(pre),
        0 < id < before.children@.len(),
        !before.live(id),
        after.frames.wf(),
        after.generation == before.generation + 1,
        after.children@ == before.children@.update(id as int, after.children@[id as int]),
        after.live(id),
        after.child(id).phase == Phase::Setup,
        after.child(id).generation == after.generation,
        after.child(id).space.wf(),
        after.child(id).space.view().is_empty(),
        retabled(before.frames@, after.frames@, id, Set::empty(), after.child(id).space.tables()),
    ensures
        output(pre, Call::CreatePartition, Output::Partition { id }),
        pool_moves(create(pre, id), State { frames: after.frames@, ..create(pre, id) }),
        after.refines(State { frames: after.frames@, ..create(pre, id) }),
{
    let post = State { frames: after.frames@, ..create(pre, id) };
    let tables = after.child(id).space.tables();
    assert forall|q: PartitionId| #[trigger] after.live(q) == (before.live(q) || q == id) by {}
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        if q != id {
            assert(before.live(q));
        }
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
        if q == id {
            assert(pool_of(after.frames@, q) =~= tables);
        } else {
            assert(pool_of(after.frames@, q) =~= pool_of(before.frames@, q));
        }
    }
    assert(after.child(id).space.view() =~= Map::empty());
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] post.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(pre.partitions.contains_key(q) <==> before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies post.partitions[q]
        == after.child_view(q) by {
        if q != id {
            assert(before.live(q));
            assert(after.child(q) == before.child(q));
        }
    }
}

/// Finalizing child `p`, which is in setup, makes the table refine the state after
/// FinalizePartition.
pub(super) proof fn lemma_finalize<A: AddressSpace>(
    before: Partitions<A>,
    after: Partitions<A>,
    pre: State,
    p: PartitionId,
)
    requires
        before.refines(pre),
        before.live(p),
        before.child(p).phase == Phase::Setup,
        after.frames == before.frames,
        after.generation == before.generation,
        after.children@ == before.children@.update(p as int, after.children@[p as int]),
        after.live(p),
        after.child(p).phase == Phase::Finalized,
        after.child(p).space == before.child(p).space,
        after.child(p).generation == before.child(p).generation,
    ensures
        valid(pre, Call::FinalizePartition { partition: p }),
        after.refines(finalize(pre, p)),
{
    let post = finalize(pre, p);
    assert forall|q: PartitionId| #[trigger] after.live(q) == before.live(q) by {}
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
    }
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] post.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(pre.partitions.contains_key(q) <==> before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies post.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
        if q != p {
            assert(after.child(q) == before.child(q));
        }
    }
}

} // verus!
