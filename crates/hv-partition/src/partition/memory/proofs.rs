// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_mm::frames::spec::moved;
use hv_spec::hypercall::memory::{map, protect, unmap};
use hv_spec::hypercall::rep::{rep_effect, rep_ok};
use hv_spec::hypercall::{Output, Rep};
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::{Cpu, FrameState, State, TlbEntry};
use vstd::prelude::*;

use super::super::proofs::lemma_retabled_hides;
use super::super::spec::pool_moves;
use super::spec::others_flushed;
use super::*;
use crate::ports::spec::{invalidated, pool_of, retabled, running};

verus! {

/// A map rep that maps guest frame `g` of child `p` to frame `f`, which was the root's alone,
/// refines hv-spec's map: the frame is shared with `p`, and `p`'s tables changed only by taking
/// pool frames.
pub(super) proof fn lemma_mapped<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu>(
    before: Partitions<A, S, E, I>,
    mid: Partitions<A, S, E, I>,
    after: Partitions<A, S, E, I>,
    pre: State,
    p: PartitionId,
    g: Gfn,
    f: Frame,
    perms: Perms,
    shared: Result<(), hv_mm::table::Error>,
)
    requires
        before.refines_reps(pre),
        before.live(p),
        pre.frames.contains_key(f),
        pre.frames[f] is Root,
        mid.frames.wf(),
        mid.root == before.root,
        mid.cpus == before.cpus,
        mid.pending == before.pending,
        mid.generation == before.generation,
        mid.children@ == before.children@.update(p as int, mid.children@[p as int]),
        mid.live(p),
        mid.child(p).phase == before.child(p).phase,
        mid.child(p).generation == before.child(p).generation,
        mid.child(p).tsc_offset == before.child(p).tsc_offset,
        mid.child(p).space.wf(),
        mid.child(p).space.view() == before.child(p).space.view().insert(
            g,
            Mapping { frame: f, perms },
        ),
        retabled(
            before.frames@,
            mid.frames@,
            p,
            before.child(p).space.tables(),
            mid.child(p).space.tables(),
        ),
        after.frames.wf(),
        after.children == mid.children,
        after.root == mid.root,
        after.cpus == mid.cpus,
        after.pending == mid.pending,
        after.generation == mid.generation,
        moved(
            mid.frames@,
            after.frames@,
            f,
            FrameState::Root,
            FrameState::Shared { child: p },
            shared,
        ),
    ensures
        pool_moves(
            map(pre, p, g, f, perms),
            State { frames: after.frames@, ..map(pre, p, g, f, perms) },
        ),
        after.refines_reps(State { frames: after.frames@, ..map(pre, p, g, f, perms) }),
{
    let mapped = map(pre, p, g, f, perms);
    let post = State { frames: after.frames@, ..mapped };
    lemma_retabled(before, mid, pre, p);
    assert(mid.frames@[f] == before.frames@[f]);
    assert(after.frames@ == mid.frames@.insert(f, FrameState::Shared { child: p }));
    assert(post.partitions[p] == after.child_view(p));
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(mid.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(mid.frames@, q) == mid.metadata(q));
        assert(pool_of(after.frames@, q) =~= pool_of(mid.frames@, q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies post.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
        if q != p {
            assert(after.child(q) == before.child(q));
        }
    }
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] post.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(pre.partitions.contains_key(q) <==> before.live(q));
    }
    assert forall|f2: Frame| #[trigger]
        post.frames.contains_key(f2) && post.frames[f2] != mapped.frames[f2] implies {
        &&& mapped.frames[f2] is HvPool
        &&& post.frames[f2] is HvPool
        &&& mapped.frames[f2]->user is Some ==> mapped.partitions.contains_key(
            mapped.frames[f2]->user->0,
        )
        &&& post.frames[f2]->user is Some ==> mapped.partitions.contains_key(
            post.frames[f2]->user->0,
        )
    } by {
        assert(mid.frames@[f2] != pre.frames[f2]);
    }
}

/// Once the pending invalidation and drain are done, the table refines what it refined between
/// reps.
pub(super) proof fn lemma_ended<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu>(
    before: Partitions<A, S, E, I>,
    after: Partitions<A, S, E, I>,
    s: State,
)
    requires
        before.refines_reps(s),
        after.frames == before.frames,
        after.children == before.children,
        after.generation == before.generation,
        after.cpus_now() == before.cpus_view(),
        after.pending is None,
        after.root.ept == before.root.ept,
        after.root.generation == before.root.generation,
        after.root.iommu.wf(),
        after.root.iommu.view() == before.root.iommu.view(),
        after.root.iommu.hidden() == before.root.iommu.hidden(),
        after.root.iommu.iotlb() == before.iotlb_view(),
        !after.root.drain,
        after.root.undrained@.is_empty(),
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

/// Invalidating a partition twice is invalidating it once, with the second generation.
proof fn lemma_invalidated_twice(m: Map<CpuId, Cpu>, p: PartitionId, g1: nat, g2: nat)
    ensures
        invalidated(invalidated(m, p, g1), p, g2) == invalidated(m, p, g2),
{
    let a = invalidated(invalidated(m, p, g1), p, g2);
    let b = invalidated(m, p, g2);
    assert forall|c: CpuId| #[trigger] a.contains_key(c) implies a[c] == b[c] by {
        if running(m[c]) == p {
            assert(m[c].flushed.insert(p, g1).insert(p, g2) =~= m[c].flushed.insert(p, g2));
            assert(m[c].tlb.filter(|e: TlbEntry| e.partition != p).filter(
                |e: TlbEntry| e.partition != p,
            ) =~= m[c].tlb.filter(|e: TlbEntry| e.partition != p));
        }
    }
    assert(a =~= b);
}

/// hv-spec's invalidation of partition `p` in `s` is `invalidated` with the next generation.
pub(in crate::partition) proof fn lemma_invalidated_state(s: State, p: PartitionId)
    ensures
        s.invalidated(p) == invalidated(s.cpus, p, s.last_gen + 1),
{
    assert(s.invalidated(p) =~= invalidated(s.cpus, p, s.last_gen + 1));
}

/// Leaving an invalidation of `p` pending, after carrying out one of another partition, gives
/// the CPUs, once it's done, that invalidating `p` in the CPUs that were pending gives.
pub(in crate::partition) proof fn lemma_pend<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu>(
    mid: Partitions<A, S, E, I>,
    after: Partitions<A, S, E, I>,
    p: u16,
    generation: u64,
)
    requires
        after.pending == Some((p, generation)),
        after.cpus_now() == others_flushed(mid.cpus_now(), mid.pending, p),
    ensures
        after.cpus_view() == invalidated(mid.cpus_view(), p as nat, generation as nat),
{
    if let Some((q, g)) = mid.pending {
        if q == p {
            lemma_invalidated_twice(mid.cpus_now(), p as nat, g as nat, generation as nat);
        }
    }
}

/// An unmap rep that skips guest frame `g` of child `p`, which isn't mapped, changes only which
/// pool frames hold `p`'s tables.
pub(super) proof fn lemma_skipped<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu>(
    before: Partitions<A, S, E, I>,
    after: Partitions<A, S, E, I>,
    pre: State,
    p: PartitionId,
    g: Gfn,
)
    requires
        before.refines_reps(pre),
        before.live(p),
        !before.child(p).space.view().contains_key(g),
        after.frames.wf(),
        after.root == before.root,
        after.cpus == before.cpus,
        after.pending == before.pending,
        after.generation == before.generation,
        after.children@ == before.children@.update(p as int, after.children@[p as int]),
        after.live(p),
        after.child(p).phase == before.child(p).phase,
        after.child(p).generation == before.child(p).generation,
        after.child(p).tsc_offset == before.child(p).tsc_offset,
        after.child(p).space.wf(),
        after.child(p).space.view() == before.child(p).space.view().remove(g),
        retabled(
            before.frames@,
            after.frames@,
            p,
            before.child(p).space.tables(),
            after.child(p).space.tables(),
        ),
    ensures
        rep_ok(pre, Rep::UnmapGpa { partition: p, gfn: g, large: false }, Output::None),
        pool_moves(
            rep_effect(pre, Rep::UnmapGpa { partition: p, gfn: g, large: false }, Output::None),
            State { frames: after.frames@, ..pre },
        ),
        after.refines_reps(State { frames: after.frames@, ..pre }),
{
    assert(pre.partitions[p] == before.child_view(p));
    assert(after.child(p).space.view() =~= before.child(p).space.view());
    lemma_pool_only(before, after, pre, p);
}

/// A rep that changes only which pool frames hold child `p`'s tables, such as a map rep that ran
/// out of memory, refines a state that differs from `pre` only by those pool frames.
pub(super) proof fn lemma_pool_only<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu>(
    before: Partitions<A, S, E, I>,
    after: Partitions<A, S, E, I>,
    pre: State,
    p: PartitionId,
)
    requires
        before.refines_reps(pre),
        before.live(p),
        after.frames.wf(),
        after.root == before.root,
        after.cpus == before.cpus,
        after.pending == before.pending,
        after.generation == before.generation,
        after.children@ == before.children@.update(p as int, after.children@[p as int]),
        after.live(p),
        after.child(p).phase == before.child(p).phase,
        after.child(p).generation == before.child(p).generation,
        after.child(p).tsc_offset == before.child(p).tsc_offset,
        after.child(p).space.wf(),
        after.child(p).space.view() == before.child(p).space.view(),
        retabled(
            before.frames@,
            after.frames@,
            p,
            before.child(p).space.tables(),
            after.child(p).space.tables(),
        ),
    ensures
        pool_moves(pre, State { frames: after.frames@, ..pre }),
        after.refines_reps(State { frames: after.frames@, ..pre }),
{
    let post = State { frames: after.frames@, ..pre };
    lemma_retabled(before, after, pre, p);
    assert forall|q: PartitionId| #[trigger] after.live(q) implies post.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
        if q != p {
            assert(after.child(q) == before.child(q));
        }
    }
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] post.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(pre.partitions.contains_key(q) <==> before.live(q));
    }
}

/// When child `p`'s tables change from `before`'s to `after`'s, and no other child's do, the
/// table stays well formed, and only pool frames of `p` move between the free pool and `p`'s
/// metadata.
proof fn lemma_retabled<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu>(
    before: Partitions<A, S, E, I>,
    after: Partitions<A, S, E, I>,
    pre: State,
    p: PartitionId,
)
    requires
        before.refines_reps(pre),
        before.live(p),
        after.frames.wf(),
        after.root == before.root,
        after.children@ == before.children@.update(p as int, after.children@[p as int]),
        after.live(p),
        after.child(p).space.wf(),
        retabled(
            before.frames@,
            after.frames@,
            p,
            before.child(p).space.tables(),
            after.child(p).space.tables(),
        ),
    ensures
        after.wf(),
        pool_moves(pre, State { frames: after.frames@, ..pre }),
{
    let from = before.child(p).space.tables();
    let to = after.child(p).space.tables();
    assert(pool_of(before.frames@, p) == from);
    lemma_retabled_hides(before, after, p, from, to);
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
        assert forall|f: Frame| #[trigger]
            pool_of(after.frames@, q).contains(f) == (if q == p {
                to.contains(f)
            } else {
                pool_of(before.frames@, q).contains(f)
            }) by {
            if from.contains(f) {
                assert(pool_of(before.frames@, p).contains(f));
            }
        }
        if q == p {
            assert(pool_of(after.frames@, q) =~= to);
        } else {
            assert(pool_of(after.frames@, q) =~= pool_of(before.frames@, q));
        }
    }
    assert forall|f: Frame| #[trigger]
        after.frames@.contains_key(f) && after.frames@[f] != pre.frames[f] implies {
        &&& pre.frames[f] is HvPool
        &&& after.frames@[f] is HvPool
        &&& pre.frames[f]->user is Some ==> pre.partitions.contains_key(pre.frames[f]->user->0)
        &&& after.frames@[f]->user is Some ==> pre.partitions.contains_key(
            after.frames@[f]->user->0,
        )
    } by {
        if from.contains(f) && !to.contains(f) {
            assert(pool_of(before.frames@, p).contains(f));
        }
    }
}

/// An unmap rep that unmaps guest frame `g` of child `p` refines hv-spec's unmap: the frame is the
/// root's alone again, `p` has the next generation, the CPUs that run `p` flush once the pending
/// invalidation is done, and `p`'s tables changed only by returning to the pool.
pub(super) proof fn lemma_unmapped<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu>(
    before: Partitions<A, S, E, I>,
    mid: Partitions<A, S, E, I>,
    after: Partitions<A, S, E, I>,
    pre: State,
    p: PartitionId,
    g: Gfn,
    unshared: Result<(), hv_mm::table::Error>,
)
    requires
        before.refines_reps(pre),
        inv(pre),
        before.live(p),
        before.child(p).space.view().contains_key(g),
        mid.frames.wf(),
        mid.root == before.root,
        mid.cpus == before.cpus,
        mid.pending == before.pending,
        mid.generation == before.generation + 1,
        mid.children@ == before.children@.update(p as int, mid.children@[p as int]),
        mid.live(p),
        mid.child(p).phase == before.child(p).phase,
        mid.child(p).generation == mid.generation,
        mid.child(p).tsc_offset == before.child(p).tsc_offset,
        mid.child(p).space.wf(),
        mid.child(p).space.view() == before.child(p).space.view().remove(g),
        retabled(
            before.frames@,
            mid.frames@,
            p,
            before.child(p).space.tables(),
            mid.child(p).space.tables(),
        ),
        after.frames.wf(),
        after.children == mid.children,
        after.root == mid.root,
        after.generation == mid.generation,
        after.pending == Some((p as u16, mid.generation)),
        after.cpus_now() == others_flushed(mid.cpus_now(), mid.pending, p as u16),
        moved(
            mid.frames@,
            after.frames@,
            before.child(p).space.view()[g].frame,
            FrameState::Shared { child: p },
            FrameState::Root,
            unshared,
        ),
    ensures
        rep_ok(pre, Rep::UnmapGpa { partition: p, gfn: g, large: false }, Output::None),
        pool_moves(unmap(pre, p, g), State { frames: after.frames@, ..unmap(pre, p, g) }),
        after.refines_reps(State { frames: after.frames@, ..unmap(pre, p, g) }),
{
    let f = pre.aspace(p)[g].frame;
    let shrunk = unmap(pre, p, g);
    let post = State { frames: after.frames@, ..shrunk };
    assert(pre.partitions[p] == before.child_view(p));
    lemma_retabled(before, mid, pre, p);
    assert(mid.frames@[f] == before.frames@[f]);
    assert(after.frames@ == mid.frames@.insert(f, FrameState::Root));
    lemma_pend(mid, after, p as u16, mid.generation);
    lemma_invalidated_state(pre, p);
    assert(post.cpus == after.cpus_view());
    assert(post.partitions[p] == after.child_view(p));
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(mid.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(mid.frames@, q) == mid.metadata(q));
        assert(pool_of(after.frames@, q) =~= pool_of(mid.frames@, q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies post.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
        if q != p {
            assert(after.child(q) == before.child(q));
        }
    }
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] post.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(pre.partitions.contains_key(q) <==> before.live(q));
    }
    assert(post.domains =~= pre.domains);
    assert(post.iotlb =~= pre.iotlb);
    assert forall|f2: Frame| #[trigger]
        post.frames.contains_key(f2) && post.frames[f2] != shrunk.frames[f2] implies {
        &&& shrunk.frames[f2] is HvPool
        &&& post.frames[f2] is HvPool
        &&& shrunk.frames[f2]->user is Some ==> shrunk.partitions.contains_key(
            shrunk.frames[f2]->user->0,
        )
        &&& post.frames[f2]->user is Some ==> shrunk.partitions.contains_key(
            post.frames[f2]->user->0,
        )
    } by {
        assert(mid.frames@[f2] != pre.frames[f2]);
    }
}

/// A protect rep that gives mapped guest frame `g` of child `p` rights `perms` refines hv-spec's
/// protect: `p` has the next generation, and the CPUs that run `p` flush once the pending
/// invalidation is done.
pub(super) proof fn lemma_protected<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu>(
    before: Partitions<A, S, E, I>,
    mid: Partitions<A, S, E, I>,
    after: Partitions<A, S, E, I>,
    pre: State,
    p: PartitionId,
    g: Gfn,
    perms: Perms,
)
    requires
        before.refines_reps(pre),
        inv(pre),
        before.live(p),
        before.child(p).space.view().contains_key(g),
        perms.read,
        mid.frames == before.frames,
        mid.root == before.root,
        mid.cpus == before.cpus,
        mid.pending == before.pending,
        mid.generation == before.generation + 1,
        mid.children@ == before.children@.update(p as int, mid.children@[p as int]),
        mid.live(p),
        mid.child(p).phase == before.child(p).phase,
        mid.child(p).generation == mid.generation,
        mid.child(p).tsc_offset == before.child(p).tsc_offset,
        mid.child(p).space.wf(),
        mid.child(p).space.tables() == before.child(p).space.tables(),
        mid.child(p).space.view() == before.child(p).space.view().insert(
            g,
            Mapping { perms, ..before.child(p).space.view()[g] },
        ),
        after.frames == mid.frames,
        after.children == mid.children,
        after.root == mid.root,
        after.generation == mid.generation,
        after.pending == Some((p as u16, mid.generation)),
        after.cpus_now() == others_flushed(mid.cpus_now(), mid.pending, p as u16),
    ensures
        rep_ok(pre, Rep::ProtectGpa { partition: p, gfn: g, perms, large: false }, Output::None),
        after.refines_reps(protect(pre, p, g, perms)),
{
    let post = protect(pre, p, g, perms);
    assert(pre.partitions[p] == before.child_view(p));
    lemma_pend(mid, after, p as u16, mid.generation);
    lemma_invalidated_state(pre, p);
    assert(post.cpus == after.cpus_view());
    assert(post.partitions[p] == after.child_view(p));
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies post.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
        if q != p {
            assert(after.child(q) == before.child(q));
        }
    }
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] post.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(pre.partitions.contains_key(q) <==> before.live(q));
    }
    assert(post.domains =~= pre.domains);
    assert(post.iotlb =~= pre.iotlb);
}

} // verus!
