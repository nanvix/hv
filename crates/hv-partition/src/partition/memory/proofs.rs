// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::hypercall::memory::protect;
use hv_spec::hypercall::rep::rep_ok;
use hv_spec::hypercall::{Output, Rep};
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::{Cpu, State, TlbEntry};
use vstd::prelude::*;

use super::spec::others_flushed;
use super::*;
use crate::ports::spec::{invalidated, pool_of, running};

verus! {

/// Once the pending invalidation is done, the table refines what it refined between reps.
pub(super) proof fn lemma_ended<A: AddressSpace, S: Shootdown>(
    before: Partitions<A, S>,
    after: Partitions<A, S>,
    s: State,
)
    requires
        before.refines_reps(s),
        after.frames == before.frames,
        after.children == before.children,
        after.generation == before.generation,
        after.cpus_now() == before.cpus_view(),
        after.pending is None,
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
pub(super) proof fn lemma_invalidated_state(s: State, p: PartitionId)
    ensures
        s.invalidated(p) == invalidated(s.cpus, p, s.last_gen + 1),
{
    assert(s.invalidated(p) =~= invalidated(s.cpus, p, s.last_gen + 1));
}

/// Leaving an invalidation of `p` pending, after carrying out one of another partition, gives
/// the CPUs, once it's done, that invalidating `p` in the CPUs that were pending gives.
pub(super) proof fn lemma_pend<A: AddressSpace, S: Shootdown>(
    mid: Partitions<A, S>,
    after: Partitions<A, S>,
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

/// A protect rep that gives mapped guest frame `g` of child `p` rights `perms` refines hv-spec's
/// protect: `p` has the next generation, and the CPUs that run `p` flush once the pending
/// invalidation is done.
pub(super) proof fn lemma_protected<A: AddressSpace, S: Shootdown>(
    before: Partitions<A, S>,
    mid: Partitions<A, S>,
    after: Partitions<A, S>,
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
        mid.cpus == before.cpus,
        mid.pending == before.pending,
        mid.generation == before.generation + 1,
        mid.children@ == before.children@.update(p as int, mid.children@[p as int]),
        mid.live(p),
        mid.child(p).phase == before.child(p).phase,
        mid.child(p).generation == mid.generation,
        mid.child(p).space.wf(),
        mid.child(p).space.tables() == before.child(p).space.tables(),
        mid.child(p).space.view() == before.child(p).space.view().insert(
            g,
            Mapping { perms, ..before.child(p).space.view()[g] },
        ),
        after.frames == mid.frames,
        after.children == mid.children,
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
    assert forall|d: DomainId| #[trigger] post.domains.contains_key(d) implies post.domains[d].owner
        == ROOT by {
        assert(pre.domains.contains_key(d));
    }
}

} // verus!
