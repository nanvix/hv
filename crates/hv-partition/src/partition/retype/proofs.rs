// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::*;
use hv_spec::state::State;
use vstd::prelude::*;

use super::*;
use crate::ports::spec::pool_of;

verus! {

/// A retype refines hv-spec's `retyped`, two invalidations of the root with the same address
/// space. It changes the root's EPT, keeping its translations and the frames that it hid. The
/// root then has two more generations, and every CPU that runs it has flushed the last one.
pub(super) proof fn lemma_retyped<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
)
    requires
        before.refines(pre),
        after == (Partitions {
            root: Root { ept: after.root.ept, ..before.root },
            cpus: after.cpus,
            history: after.history,
            from: after.from,
            root_flushed: after.root_flushed,
            ..before
        }),
        after.root.ept.wf(),
        after.root.ept.root_table() == before.root.ept.root_table(),
        after.root.ept.reserve() == before.root.ept.reserve(),
        after.root.ept.view() == before.root.ept.view(),
        after.root.ept.hidden() == before.root.ept.hidden(),
        after.cpus.last() == before.cpus.last() + 2,
        after.cpus.generation(ROOT) == Some(after.cpus.last()),
        forall|q: nat|
            q != ROOT ==> #[trigger] after.cpus.generation(q) == before.cpus.generation(q),
        forall|q: nat| !#[trigger] after.cpus.pending(q),
        after.caches_safe(),
    ensures
        after.refines(retyped(pre)),
{
    let a = pre.aspace(ROOT);
    let mid = pre.shrunk(ROOT, a);
    let post = retyped(pre);
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
    }
    assert forall|q: PartitionId| #[trigger]
        after.cpus.generation(q) is Some <==> (q == ROOT || after.live(q)) by {
        assert(before.cpus.generation(q) is Some <==> (q == ROOT || before.live(q)));
    }
    assert(mid.partitions[ROOT].vps == pre.partitions[ROOT].vps);
    assert(post.partitions[ROOT].vps == pre.partitions[ROOT].vps);
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] post.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(mid.partitions.contains_key(q) <==> pre.partitions.contains_key(q));
        assert(pre.partitions.contains_key(q) <==> before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies post.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
        assert(mid.partitions[q] == pre.partitions[q]);
        assert(pre.partitions[q] == before.child_view(q));
    }
}

} // verus!
