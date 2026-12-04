// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::hypercall::partition::set_msr_policy;
use hv_spec::prim::*;
use hv_spec::state::{Policy, State};
use vstd::prelude::*;

use super::super::spec::*;
use super::*;
use crate::ports::spec::{msr_set, pool_of};

verus! {

/// The MSRs of the first `k + 1` ranges: those of the first `k`, and range `k`'s.
pub(super) proof fn lemma_msr_set_take(ranges: Seq<(u32, u32)>, k: int)
    requires
        0 <= k < ranges.len(),
    ensures
        msr_set(ranges.take(k + 1)) == msr_set(ranges.take(k)).union(
            Set::<nat>::range(ranges[k].0 as nat, ranges[k].1 as nat + 1),
        ),
{
    assert(ranges.take(k + 1).drop_last() =~= ranges.take(k));
    assert(ranges.take(k + 1).last() == ranges[k]);
}

/// Each MSR of range `k` is one of the ranges' MSRs.
pub(super) proof fn lemma_msr_set_holds(ranges: Seq<(u32, u32)>, k: int, m: nat)
    requires
        0 <= k < ranges.len(),
        ranges[k].0 <= m <= ranges[k].1,
    ensures
        msr_set(ranges).contains(m),
    decreases ranges.len(),
{
    let rest = ranges.drop_last();
    if k < ranges.len() - 1 {
        assert(rest[k] == ranges[k]);
        lemma_msr_set_holds(rest, k, m);
    } else {
        assert(ranges.last() == ranges[k]);
    }
}

/// A table whose VP directory gave child `p` the MSR policy `msrs`, and changed nothing else,
/// refines the state after SetMsrPolicy.
pub(super) proof fn lemma_msr_policy<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    p: PartitionId,
    msrs: Set<nat>,
)
    requires
        before.refines(pre),
        before.live(p),
        after == (Partitions { vps: after.vps, ..before }),
        after.vps.wf(),
        after.vps.cpus() == before.vps.cpus(),
        after.vps.msrs(p) == Some(msrs),
        forall|q: nat| q != p ==> #[trigger] after.vps.msrs(q) == before.vps.msrs(q),
        forall|q: nat| #[trigger] after.vps.phase(q) == before.vps.phase(q),
        forall|q: nat| #[trigger] after.vps.vps(q) == before.vps.vps(q),
        forall|q: nat| #[trigger] after.vps.metadata(q) == before.vps.metadata(q),
        forall|q: nat| #[trigger] after.vps.tsc_offset(q) == before.vps.tsc_offset(q),
        after.vps.held() == before.vps.held(),
    ensures
        after.refines(set_msr_policy(pre, p, msrs)),
{
    let post = set_msr_policy(pre, p, msrs);
    assert(pre.partitions[p] == before.child_view(p));
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
    }
    assert forall|q: PartitionId| #[trigger] after.vps.phase(q) == after.phase(q) by {
        assert(before.vps.phase(q) == before.phase(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(
        q,
    ).space.tables().disjoint(after.vps.metadata(q)) by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId, i: nat|
        #![trigger after.vps.vps(q)[i]]
        after.vps.vps(q).contains_key(i) implies after.vps.vps(q)[i].run is Idle by {
        assert(before.vps.vps(q)[i] == after.vps.vps(q)[i]);
    }
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] post.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(pre.partitions.contains_key(q) <==> before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies post.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
        if q == p {
            assert(post.partitions[q].policy == Policy { msrs });
        }
    }
    crate::partition::coverage::lemma_covers_kept(before, after);
    crate::partition::pool_side::lemma_hidden_kept(before, after);
    crate::partition::o1::table::lemma_discs_kept(before, after);
    crate::partition::o1::release::lemma_unreached_kept(before, after);
    crate::partition::o1::drops::lemma_drops_kept(before, after);
}

} // verus!
