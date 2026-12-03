// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::hypercall::memory::{deposit, withdraw, withdraw_valid};
use hv_spec::hypercall::rep::rep_ok;
use hv_spec::hypercall::spec::drop_frame;
use hv_spec::hypercall::{Output, Rep};
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::{FrameState, State, root_identity};
use vstd::prelude::*;

use super::super::memory::proofs::{lemma_invalidated_state, lemma_pend};
use super::super::memory::spec::others_flushed;
use super::*;
use crate::ports::spec::pool_of;

verus! {

/// A rep that leaves what hv-spec sees as it was, such as one that hides a frame, fails, and
/// reveals it again, leaves the table refining the same state: the root's maps still hide every
/// pool frame.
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
        after.generation == before.generation,
        after.cpus == before.cpus,
        after.pending == before.pending,
        after.root.generation == before.root.generation,
        after.root.drain == before.root.drain,
        after.root.undrained == before.root.undrained,
        after.root.ept.wf(),
        after.root.ept.view() == before.root.ept.view(),
        after.root.iommu.wf(),
        after.root.iommu.view() == before.root.iommu.view(),
        after.root.iommu.iotlb() == before.root.iommu.iotlb(),
        forall|f: Frame|
            #![trigger before.frames@[f]]
            before.frames@.contains_key(f) && before.frames@[f] is HvPool ==> after.hides(f),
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
    assert(after.iotlb_view() =~= before.iotlb_view());
}

/// An identity map translates each of its guest frames to itself, so dropping a frame's
/// translations removes the translation of the guest frame with its number.
proof fn lemma_drop_identity(frames: Map<Frame, FrameState>, perms: Perms, f: Frame)
    ensures
        drop_frame(root_identity(frames, perms), f) == root_identity(frames, perms).remove(f),
{
    assert(drop_frame(root_identity(frames, perms), f) =~= root_identity(frames, perms).remove(f));
}

/// The root's EPT and identity domain translate root frame `f` to itself, as the identity maps
/// that the invariant says the root's address space and identity domain are.
pub(super) proof fn lemma_identity<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu>(
    t: Partitions<A, S, E, I>,
    s: State,
    f: Frame,
)
    requires
        t.refines_reps(s),
        inv(s),
        s.frames.contains_key(f),
        s.frames[f] is Root,
    ensures
        t.root.ept.view().contains_key(f),
        t.root.ept.view()[f] == (Mapping { frame: f, perms: Perms::all() }),
        t.root.iommu.view().contains_key(f),
        t.root.iommu.view()[f] == (Mapping { frame: f, perms: Perms::dma() }),
        drop_frame(s.aspace(ROOT), f) == t.root.ept.view().remove(f),
        drop_frame(s.domains[ROOT_DOMAIN].map, f) == t.root.iommu.view().remove(f),
{
    lemma_drop_identity(s.frames, Perms::all(), f);
    lemma_drop_identity(s.frames, Perms::dma(), f);
}

/// A deposit rep that hides root frame `f` in the root's EPT and identity domain, and puts it in
/// the pool, refines hv-spec's deposit: the root has the next generation, the CPUs that run it
/// flush once the pending invalidation is done, and the IOTLBs drop `f` once the pending drain
/// is.
pub(super) proof fn lemma_deposited<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu>(
    before: Partitions<A, S, E, I>,
    mid: Partitions<A, S, E, I>,
    after: Partitions<A, S, E, I>,
    pre: State,
    f: Frame,
)
    requires
        before.refines_reps(pre),
        inv(pre),
        pre.frames.contains_key(f),
        pre.frames[f] is Root,
        mid.frames.wf(),
        mid.frames@ == before.frames@.insert(f, FrameState::HvPool { user: None }),
        mid.children == before.children,
        mid.cpus == before.cpus,
        mid.pending == before.pending,
        mid.generation == before.generation + 1,
        mid.root.generation == mid.generation,
        mid.root.drain,
        mid.root.undrained@ == before.root.undrained@.insert(f),
        mid.root.ept.wf(),
        mid.root.ept.view() == before.root.ept.view().remove(f),
        mid.root.ept.hidden() == before.root.ept.hidden().insert(f),
        mid.root.iommu.wf(),
        mid.root.iommu.view() == before.root.iommu.view().remove(f),
        mid.root.iommu.hidden() == before.root.iommu.hidden().insert(f),
        mid.root.iommu.iotlb() == before.root.iommu.iotlb(),
        after.frames == mid.frames,
        after.children == mid.children,
        after.root == mid.root,
        after.generation == mid.generation,
        after.pending == Some((0u16, mid.generation)),
        after.cpus_now() == others_flushed(mid.cpus_now(), mid.pending, 0u16),
    ensures
        rep_ok(pre, Rep::Deposit { frame: f }, Output::None),
        after.refines_reps(deposit(pre, f)),
{
    let post = deposit(pre, f);
    lemma_identity(before, pre, f);
    lemma_pend(mid, after, 0u16, mid.generation);
    lemma_invalidated_state(pre, ROOT);
    assert(post.cpus == after.cpus_view());
    assert(post.iotlb =~= after.iotlb_view());
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
        assert(pool_of(after.frames@, q) =~= pool_of(before.frames@, q));
    }
    assert forall|g: Frame|
        #![trigger after.frames@[g]]
        after.frames@.contains_key(g) && after.frames@[g] is HvPool implies after.hides(g) by {
        if g != f {
            assert(before.frames@[g] is HvPool);
        }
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
        after.root.drain == before.root.drain,
        after.root.undrained == before.root.undrained,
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
    assert(after.iotlb_view() =~= before.iotlb_view());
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
