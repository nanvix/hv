// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::hypercall::memory::{withdraw, withdraw_valid};
use hv_spec::prim::*;
use hv_spec::state::{FrameState, State};
use vstd::prelude::*;

use super::*;
use crate::ports::spec::pool_of;

verus! {

/// A rep that leaves what hv-spec sees as it was, such as a withdraw rep that finds no free
/// frame, leaves the table refining the same state.
pub(super) proof fn lemma_unchanged<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu>(
    before: Partitions<A, S, E, I>,
    after: Partitions<A, S, E, I>,
    s: State,
)
    requires
        before.refines_reps(s),
        after.frames.wf(),
        after.frames@ == before.frames@,
        after.children == before.children,
        after.root == before.root,
        after.generation == before.generation,
        after.cpus == before.cpus,
        after.pending == before.pending,
    ensures
        after.refines_reps(s),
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

/// A withdraw rep that returns free pool frame `f` to the root, and reveals it in the root's EPT
/// and identity domain, refines hv-spec's withdraw: the root's address space and identity domain
/// translate `f` again.
pub(super) proof fn lemma_withdrawn<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu>(
    before: Partitions<A, S, E, I>,
    after: Partitions<A, S, E, I>,
    pre: State,
    f: Frame,
)
    requires
        before.refines_reps(pre),
        withdraw_valid(pre, f),
        after.frames.wf(),
        after.frames@ == before.frames@.insert(f, FrameState::Root),
        after.children == before.children,
        after.generation == before.generation,
        after.cpus == before.cpus,
        after.pending == before.pending,
        after.root.generation == before.root.generation,
        after.root.ept.wf(),
        after.root.ept.view() == before.root.ept.view().insert(
            f,
            Mapping { frame: f, perms: Perms::all() },
        ),
        after.root.ept.hidden() == before.root.ept.hidden().remove(f),
        after.root.iommu.wf(),
        after.root.iommu.view() == before.root.iommu.view().insert(
            f,
            Mapping { frame: f, perms: Perms::dma() },
        ),
        after.root.iommu.hidden() == before.root.iommu.hidden().remove(f),
        after.root.iommu.iotlb() == before.root.iommu.iotlb(),
    ensures
        after.refines_reps(withdraw(pre, f)),
{
    let post = withdraw(pre, f);
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
        assert(pool_of(after.frames@, q) =~= pool_of(before.frames@, q));
    }
    assert forall|f2: Frame|
        #![trigger after.frames@[f2]]
        after.frames@.contains_key(f2) && after.frames@[f2] is HvPool implies after.hides(f2) by {
        assert(before.frames@[f2] is HvPool);
    }
    assert(post.domains.dom() =~= set![ROOT_DOMAIN]);
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] post.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(pre.partitions.contains_key(q) <==> before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies post.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
    }
}

} // verus!
