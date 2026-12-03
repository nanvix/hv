// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::hypercall::vp::{create, delete};
use hv_spec::hypercall::{Call, valid};
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::{Activity, RunState, State, Vp};
use vstd::prelude::*;

use super::super::proofs::lemma_retabled_hides;
use super::super::spec::*;
use super::*;
use crate::ports::spec::{pool_of, retabled};

verus! {

/// A table whose VP directory changed nothing that hv-spec sees, such as when a CreateVp that found
/// no pool frame gave back the frames that it took, refines the same state.
pub(super) proof fn lemma_kept<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    s: State,
)
    requires
        before.refines(s),
        after == (Partitions { frames: after.frames, vps: after.vps, ..before }),
        after.frames.wf(),
        after.frames@ == before.frames@,
        after.vps.wf(),
        forall|q: nat| #[trigger] after.vps.phase(q) == before.vps.phase(q),
        forall|q: nat| #[trigger] after.vps.vps(q) == before.vps.vps(q),
        forall|q: nat| #[trigger] after.vps.metadata(q) == before.vps.metadata(q),
    ensures
        after.refines(s),
{
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
    }
    assert forall|q: PartitionId| #[trigger] after.vps.phase(q) == after.phase(q) by {
        assert(before.vps.phase(q) == before.phase(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies s.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(
        q,
    ).space.tables().disjoint(after.vps.metadata(q)) by {
        assert(before.live(q));
    }
    crate::partition::coverage::lemma_covers_kept(before, after);
    crate::partition::pool_side::lemma_hidden_kept(before, after);
}

/// A new VP of child `v.partition`, with run page `pages`, whose records took free pool frames,
/// makes the table refine the state after CreateVp, once those frames are counted.
pub(super) proof fn lemma_created<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    v: VpRef,
    pages: Set<Frame>,
)
    requires
        before.refines(pre),
        inv(pre),
        before.live(v.partition),
        after == (Partitions { frames: after.frames, vps: after.vps, ..before }),
        after.frames.wf(),
        after.vps.wf(),
        forall|q: nat| #[trigger] after.vps.phase(q) == before.vps.phase(q),
        forall|q: nat| q != v.partition ==> #[trigger] after.vps.vps(q) == before.vps.vps(q),
        forall|q: nat|
            q != v.partition ==> #[trigger] after.vps.metadata(q) == before.vps.metadata(q),
        after.vps.vps(v.partition) == before.vps.vps(v.partition).insert(
            v.index,
            Vp {
                run: RunState::Idle,
                activity: Activity::Active,
                regs: Map::empty(),
                events: Set::empty(),
                cpuid: Map::empty(),
                run_page: pages,
            },
        ),
        before.vps.metadata(v.partition) <= after.vps.metadata(v.partition),
        retabled(
            before.frames@,
            after.frames@,
            v.partition,
            before.vps.metadata(v.partition),
            after.vps.metadata(v.partition),
        ),
    ensures
        pool_moves(create(pre, v, pages), State { frames: after.frames@, ..create(pre, v, pages) }),
        after.refines(State { frames: after.frames@, ..create(pre, v, pages) }),
{
    let p = v.partition;
    let created = create(pre, v, pages);
    let post = State { frames: after.frames@, ..created };
    let tables = before.child(p).space.tables();
    let from = before.vps.metadata(p);
    let to = after.vps.metadata(p);
    assert(pool_of(before.frames@, p) == tables + from);
    assert(pre.partitions[p] == before.child_view(p));
    lemma_retabled_hides(before, after, p, from, to);
    assert forall|f: Frame| #[trigger] to.contains(f) && !from.contains(f) implies !pool_of(
        before.frames@,
        p,
    ).contains(f) by {}
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
        assert forall|f: Frame| #[trigger]
            pool_of(after.frames@, q).contains(f) == (if q == p {
                tables.contains(f) || to.contains(f)
            } else {
                pool_of(before.frames@, q).contains(f)
            }) by {
            if tables.contains(f) || from.contains(f) {
                assert(pool_of(before.frames@, p).contains(f));
            }
            if pool_of(after.frames@, q).contains(f) && !(to.contains(f) && !from.contains(f)) {
                assert(after.frames@[f] == before.frames@[f]);
                assert(pool_of(before.frames@, q).contains(f));
            }
        }
        if q == p {
            assert(pool_of(after.frames@, q) =~= tables + to);
        } else {
            assert(pool_of(after.frames@, q) =~= pool_of(before.frames@, q));
        }
    }
    assert forall|f: Frame| tables.contains(f) implies !to.contains(f) by {
        assert(pool_of(before.frames@, p).contains(f));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(
        q,
    ).space.tables().disjoint(after.vps.metadata(q)) by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.vps.phase(q) == after.phase(q) by {
        assert(before.vps.phase(q) == before.phase(q));
    }
    assert(after.vps.vps(p).contains_key(v.index));
    assert forall|q: PartitionId, i: nat|
        #![trigger after.vps.vps(q)[i]]
        after.vps.vps(q).contains_key(i) implies after.vps.vps(q)[i].run is Idle by {
        if q != p || i != v.index {
            assert(before.vps.vps(q)[i] == after.vps.vps(q)[i]);
        }
    }
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] post.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(pre.partitions.contains_key(q) <==> before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies post.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
        if q == p {
            assert(post.partitions[q].vps =~= after.vps.vps(q));
        }
    }
    assert(post.frames.dom() =~= created.frames.dom());
    assert forall|f: Frame| #[trigger]
        post.frames.contains_key(f) && post.frames[f] != created.frames[f] implies {
        &&& created.frames[f] is HvPool
        &&& post.frames[f] is HvPool
        &&& created.frames[f]->user is Some ==> created.partitions.contains_key(
            created.frames[f]->user->0,
        )
        &&& post.frames[f]->user is Some ==> created.partitions.contains_key(
            post.frames[f]->user->0,
        )
    } by {
        assert(after.frames@[f] != before.frames@[f]);
    }
    crate::partition::coverage::lemma_covers_kept(before, after);
    crate::partition::pool_side::lemma_taken(before, after, pre);
}

/// Deleting VP `v`, which the lock holder's view shows idle, once its records returned to the free
/// pool, makes the table refine the state after DeleteVp.
pub(super) proof fn lemma_deleted<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    v: VpRef,
)
    requires
        before.refines(pre),
        before.live(v.partition),
        before.vps.vps(v.partition).contains_key(v.index),
        after == (Partitions { frames: after.frames, vps: after.vps, ..before }),
        after.frames.wf(),
        after.vps.wf(),
        forall|q: nat| #[trigger] after.vps.phase(q) == before.vps.phase(q),
        forall|q: nat| q != v.partition ==> #[trigger] after.vps.vps(q) == before.vps.vps(q),
        forall|q: nat|
            q != v.partition ==> #[trigger] after.vps.metadata(q) == before.vps.metadata(q),
        after.vps.vps(v.partition) == before.vps.vps(v.partition).remove(v.index),
        after.vps.metadata(v.partition) <= before.vps.metadata(v.partition),
        after.vps.vps(v.partition).is_empty() ==> after.vps.metadata(v.partition).is_empty(),
        retabled(
            before.frames@,
            after.frames@,
            v.partition,
            before.vps.metadata(v.partition),
            after.vps.metadata(v.partition),
        ),
    ensures
        valid(pre, Call::DeleteVp { vp: v }),
        pool_moves(delete(pre, v), State { frames: after.frames@, ..delete(pre, v) }),
        after.refines(State { frames: after.frames@, ..delete(pre, v) }),
{
    let p = v.partition;
    let deleted = delete(pre, v);
    let post = State { frames: after.frames@, ..deleted };
    let tables = before.child(p).space.tables();
    let from = before.vps.metadata(p);
    let to = after.vps.metadata(p);
    assert(pool_of(before.frames@, p) == tables + from);
    assert(pre.partitions[p] == before.child_view(p));
    assert(pre.vp(v).run is Idle);
    lemma_retabled_hides(before, after, p, from, to);
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
        assert forall|f: Frame| #[trigger]
            pool_of(after.frames@, q).contains(f) == (if q == p {
                tables.contains(f) || to.contains(f)
            } else {
                pool_of(before.frames@, q).contains(f)
            }) by {
            if tables.contains(f) || from.contains(f) {
                assert(pool_of(before.frames@, p).contains(f));
            }
            if pool_of(after.frames@, q).contains(f) && !(from.contains(f) && !to.contains(f)) {
                assert(after.frames@[f] == before.frames@[f]);
                assert(pool_of(before.frames@, q).contains(f));
            }
        }
        if q == p {
            assert(pool_of(after.frames@, q) =~= tables + to);
        } else {
            assert(pool_of(after.frames@, q) =~= pool_of(before.frames@, q));
        }
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(
        q,
    ).space.tables().disjoint(after.vps.metadata(q)) by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.vps.phase(q) == after.phase(q) by {
        assert(before.vps.phase(q) == before.phase(q));
    }
    assert forall|q: PartitionId, i: nat|
        #![trigger after.vps.vps(q)[i]]
        after.vps.vps(q).contains_key(i) implies after.vps.vps(q)[i].run is Idle by {
        assert(before.vps.vps(q)[i] == after.vps.vps(q)[i]);
    }
    assert(pre.routes =~= Set::empty());
    assert(deleted.routes =~= Set::empty());
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] post.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(pre.partitions.contains_key(q) <==> before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies post.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
        if q == p {
            assert(post.partitions[q].vps =~= after.vps.vps(q));
        }
    }
    assert(post.frames.dom() =~= deleted.frames.dom());
    assert forall|f: Frame| #[trigger]
        post.frames.contains_key(f) && post.frames[f] != deleted.frames[f] implies {
        &&& deleted.frames[f] is HvPool
        &&& post.frames[f] is HvPool
        &&& deleted.frames[f]->user is Some ==> deleted.partitions.contains_key(
            deleted.frames[f]->user->0,
        )
        &&& post.frames[f]->user is Some ==> deleted.partitions.contains_key(
            post.frames[f]->user->0,
        )
    } by {
        assert(after.frames@[f] != before.frames@[f]);
        assert(pool_of(before.frames@, p).contains(f));
    }
    crate::partition::coverage::lemma_covers_kept(before, after);
    crate::partition::pool_side::lemma_hidden_kept(before, after);
}

} // verus!
