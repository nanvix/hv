// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::hypercall::memory::{deposit, withdraw, withdraw_valid};
use hv_spec::hypercall::rep::rep_ok;
use hv_spec::hypercall::spec::drop_frame;
use hv_spec::hypercall::{Output, Rep};
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::proofs::lemma_root_space_frame;
use hv_spec::state::{FrameState, Platform, State, hidden_pages, root_domain, root_space};
use vstd::prelude::*;

use super::*;
use crate::ports::spec::pool_of;

verus! {

/// A rep that leaves what hv-spec sees as it was, such as one that hides a frame, fails, and
/// reveals it again, leaves the table refining the same state: the root's maps still hide every
/// pool frame, and the IOTLBs cache no more hidden frames than they did. It may leave a drain
/// pending, as such a rep does on IOMMUs whose reveals drain.
pub(super) proof fn lemma_unchanged<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    s: State,
)
    requires
        before.refines_reps(s),
        after.frames.wf(),
        after.frames@ == before.frames@,
        after.children == before.children,
        after.cpus == before.cpus,
        after.pending == before.pending,
        after.vps == before.vps,
        after.tsc_hz == before.tsc_hz,
        after.apic == before.apic,
        before.root.drain ==> after.root.drain,
        after.root.ept.wf(),
        after.root.ept.root_table() == before.root.ept.root_table(),
        after.root.ept.reserve() == before.root.ept.reserve(),
        after.root.ept.view() == before.root.ept.view(),
        after.root.iommu.wf(),
        after.root.iommu.reserve() == before.root.iommu.reserve(),
        after.root.iommu.view() == before.root.iommu.view(),
        after.root.iommu.stale() <= before.root.iommu.stale(),
        forall|f: Frame|
            #![trigger before.frames@[f]]
            before.frames@.contains_key(f) && before.frames@[f] is HvPool ==> after.hides(f),
        after.caches_safe(),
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
    if !after.root.drain {
        assert(after.root.iommu.stale() =~= Set::empty());
    }
}

/// The root's space and identity domain translate root frame `f`, which is neither the frame of
/// all ones nor a hidden function's ECAM page, at the guest frame with its number alone, to
/// itself, so dropping `f`'s translations removes that guest frame's. Every other translation is
/// an identity one or a hidden page's onto the frame of all ones (`lemma_root_space_frame`).
proof fn lemma_drop_root(frames: Map<Frame, FrameState>, platform: Platform, f: Frame)
    requires
        frames.contains_key(f),
        frames[f] is Root,
        platform.ones != Some(f),
        !hidden_pages(platform).contains(f),
    ensures
        root_space(frames, platform).contains_key(f),
        root_space(frames, platform)[f] == (Mapping { frame: f, perms: Perms::all() }),
        root_domain(frames, platform).contains_key(f),
        root_domain(frames, platform)[f] == (Mapping { frame: f, perms: Perms::dma() }),
        drop_frame(root_space(frames, platform), f) == root_space(frames, platform).remove(f),
        drop_frame(root_domain(frames, platform), f) == root_domain(frames, platform).remove(f),
{
    let space = root_space(frames, platform);
    assert forall|g: Gfn| #[trigger] space.contains_key(g) implies (space[g].frame == f <==> g
        == f) by {
        lemma_root_space_frame(frames, platform, g);
    }
    assert(drop_frame(space, f) =~= space.remove(f));
    assert(drop_frame(root_domain(frames, platform), f) =~= root_domain(frames, platform).remove(
        f,
    ));
}

/// The root's EPT and identity domain translate root frame `f` to itself, as the root's space and
/// identity domain that the invariant says the root's address space and identity domain are: `f`
/// is neither the frame of all ones, which is reserved, nor a hidden function's ECAM page, which
/// is hv's.
pub(super) proof fn lemma_identity<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t: Partitions<A, S, E, I, V>,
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
    assert(!hidden_pages(s.platform).contains(f));
    lemma_drop_root(s.frames, s.platform, f);
}

/// A deposit rep that hides root frame `f` in the root's EPT and identity domain, and puts it in
/// the pool, refines hv-spec's deposit: the root has the next generation, and the CPUs that run
/// it flush once the pending invalidation is done. The IOTLBs may cache `f` until the pending
/// drain.
pub(super) proof fn lemma_deposited<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    mid: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    f: Frame,
)
    requires
        before.refines_reps(pre),
        inv(pre),
        pre.frames.contains_key(f),
        pre.frames[f] is Root,
        !pre.in_run_page(f),
        mid.frames.wf(),
        mid.frames@ == before.frames@.insert(f, FrameState::HvPool { user: None }),
        mid.children == before.children,
        mid.cpus == before.cpus,
        mid.pending == before.pending,
        mid.vps == before.vps,
        mid.tsc_hz == before.tsc_hz,
        mid.apic == before.apic,
        mid.root.drain,
        mid.root.ept.wf(),
        mid.root.ept.root_table() == before.root.ept.root_table(),
        mid.root.ept.reserve() == before.root.ept.reserve(),
        mid.root.ept.view() == before.root.ept.view().remove(f),
        mid.root.ept.hidden() == before.root.ept.hidden().insert(f),
        mid.root.iommu.wf(),
        mid.root.iommu.reserve() == before.root.iommu.reserve(),
        mid.root.iommu.view() == before.root.iommu.view().remove(f),
        mid.root.iommu.hidden() == before.root.iommu.hidden().insert(f),
        after.frames == mid.frames,
        after.children == mid.children,
        after.root == mid.root,
        after.pending == Some(0u16),
        after.vps == mid.vps,
        after.tsc_hz == mid.tsc_hz,
        after.apic == mid.apic,
        after.cpus.last() == mid.cpus.last() + 1,
        after.cpus.generation(ROOT) == Some(after.cpus.last()),
        forall|q: nat| q != ROOT ==> #[trigger] after.cpus.generation(q) == mid.cpus.generation(q),
        forall|q: nat| #[trigger] after.cpus.pending(q) == (q == ROOT),
        after.caches_safe(),
    ensures
        rep_ok(pre, Rep::Deposit { frame: f }, Output::None),
        after.refines_reps(deposit(pre, f)),
{
    let post = deposit(pre, f);
    lemma_identity(before, pre, f);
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
/// translate `f` again. It may leave a drain pending, as it does on IOMMUs whose reveals drain.
pub(super) proof fn lemma_withdrawn<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    f: Frame,
)
    requires
        before.refines_reps(pre),
        withdraw_valid(pre, f),
        after.frames.wf(),
        after.frames@ == before.frames@.insert(f, FrameState::Root),
        after.children == before.children,
        after.cpus == before.cpus,
        after.pending == before.pending,
        after.vps == before.vps,
        after.tsc_hz == before.tsc_hz,
        after.apic == before.apic,
        before.root.drain ==> after.root.drain,
        after.root.ept.wf(),
        after.root.ept.root_table() == before.root.ept.root_table(),
        after.root.ept.reserve() == before.root.ept.reserve(),
        after.root.ept.view() == before.root.ept.view().insert(
            f,
            Mapping { frame: f, perms: Perms::all() },
        ),
        after.root.ept.hidden() == before.root.ept.hidden().remove(f),
        after.root.iommu.wf(),
        after.root.iommu.reserve() == before.root.iommu.reserve(),
        after.root.iommu.view() == before.root.iommu.view().insert(
            f,
            Mapping { frame: f, perms: Perms::dma() },
        ),
        after.root.iommu.hidden() == before.root.iommu.hidden().remove(f),
        after.root.iommu.stale() == before.root.iommu.stale().remove(f),
        after.caches_safe(),
    ensures
        after.refines_reps(withdraw(pre, f)),
{
    let post = withdraw(pre, f);
    if !after.root.drain {
        assert(after.root.iommu.stale() =~= Set::empty());
    }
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
