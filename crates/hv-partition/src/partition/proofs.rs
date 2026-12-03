// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_mm::table::PARTITIONS;
use hv_spec::hypercall::partition::{create, delete, finalize, property_valid, set_property};
use hv_spec::hypercall::{Call, Output, output, valid};
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::{State, root_identity};
use hv_spec::system::init;
use vstd::prelude::*;

use super::spec::*;
use super::*;
use crate::ports::spec::{pool_of, retabled};

verus! {

/// The table that `new` builds, with every slot empty, refines the initial states with its frames,
/// the root's identity maps, and its generations, where only the root has one.
pub(super) proof fn lemma_new<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t: Partitions<A, S, E, I, V>,
    s: State,
)
    requires
        init(s),
        t.frames.wf(),
        t.frames@ == s.frames,
        t.root.ept.wf(),
        t.root.iommu.wf(),
        t.root.ept.view() == root_identity(t.frames@, Perms::all()),
        t.root.iommu.view() == root_identity(t.frames@, Perms::dma()),
        t.root.iommu.stale().is_empty(),
        !t.root.drain,
        s.last_gen == t.cpus.last(),
        s.partitions[ROOT].ept_gen == t.cpus.generation(ROOT)->0,
        forall|p: nat| #[trigger] t.cpus.generation(p) is Some <==> p == ROOT,
        forall|p: nat| !#[trigger] t.cpus.pending(p),
        t.pending is None,
        1 <= t.children@.len() <= PARTITIONS,
        forall|i: int| 0 <= i < t.children@.len() ==> t.children@[i] is None,
        s.platform.partition_cap == t.children@.len(),
        t.vps.wf(),
        forall|p: nat| #[trigger] t.vps.phase(p) is None,
        forall|p: nat| #[trigger] t.vps.vps(p).is_empty(),
        forall|p: nat| #[trigger] t.vps.metadata(p).is_empty(),
    ensures
        t.refines(s),
{
    assert forall|p: PartitionId| #[trigger] pool_of(t.frames@, p) == t.metadata(p) by {
        assert(pool_of(t.frames@, p) =~= Set::empty());
    }
    assert forall|p: PartitionId| #[trigger] t.vps.phase(p) == t.phase(p) by {}
    assert forall|p: PartitionId, i: nat|
        #![trigger t.vps.vps(p)[i]]
        t.vps.vps(p).contains_key(i) implies t.vps.vps(p)[i].run is Idle by {
        assert(t.vps.vps(p).dom().is_empty());
    }
    assert forall|p: PartitionId| p != ROOT implies (#[trigger] s.partitions.contains_key(p)
        <==> t.live(p)) by {
        assert(s.partitions.dom() == set![ROOT]);
    }
    assert(s.domains.dom() == set![ROOT_DOMAIN]);
}

/// Once every slot is live, the table represents as many partitions as its capacity, which is
/// the cap: hv has no room for another, so CreatePartition isn't valid.
pub(super) proof fn lemma_full<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t: Partitions<A, S, E, I, V>,
    s: State,
)
    requires
        t.refines(s),
        forall|p: nat| 0 < p < t.children@.len() ==> #[trigger] t.live(p),
    ensures
        !valid(s, Call::CreatePartition),
{
    broadcast use vstd::set_lib::range_set_properties;

    let ids = Set::<nat>::range(0, t.children@.len());
    assert forall|p: PartitionId| #[trigger] s.partitions.contains_key(p) implies ids.contains(
        p,
    ) by {
        if p != ROOT {
            assert(t.live(p));
        }
    }
    assert forall|p: PartitionId| #[trigger] ids.contains(p) implies s.partitions.contains_key(
        p,
    ) by {
        if p != ROOT {
            assert(t.live(p));
        }
    }
    assert(s.partitions.dom() =~= ids);
}

/// While slot `i` is free, the table represents fewer partitions than its capacity, which is the
/// cap: hv has room for another, so CreatePartition is valid.
pub(super) proof fn lemma_room<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t: Partitions<A, S, E, I, V>,
    s: State,
    i: nat,
)
    requires
        t.refines(s),
        0 < i < t.children@.len(),
        !t.live(i),
    ensures
        valid(s, Call::CreatePartition),
{
    broadcast use vstd::set_lib::range_set_properties;

    let ids = Set::<nat>::range(0, t.children@.len()).remove(i);
    assert forall|p: PartitionId| #[trigger] s.partitions.contains_key(p) implies ids.contains(
        p,
    ) by {
        if p != ROOT {
            assert(t.live(p));
        }
    }
    vstd::set_lib::lemma_len_subset(s.partitions.dom(), ids);
}

/// While slot `i` is free and every slot below it is live, `i` is the lowest identifier that
/// names no partition.
pub(super) proof fn lemma_lowest<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t: Partitions<A, S, E, I, V>,
    s: State,
    i: nat,
)
    requires
        t.refines(s),
        0 < i < t.children@.len(),
        !t.live(i),
        forall|p: nat| 0 < p < i ==> #[trigger] t.live(p),
    ensures
        lowest_unused(s.partitions.dom(), i),
{
    assert forall|q: PartitionId| 0 < q < i implies #[trigger] s.partitions.dom().contains(q) by {
        assert(t.live(q));
        assert(s.partitions.contains_key(q));
    }
    assert(!s.partitions.contains_key(i));
}

/// CreatePartition's identifier is a function of the identifiers in use alone, which only the
/// root's calls change (T6): the lowest unused one is unique.
pub proof fn lemma_lowest_unused(ids: Set<PartitionId>, a: PartitionId, b: PartitionId)
    requires
        lowest_unused(ids, a),
        lowest_unused(ids, b),
    ensures
        a == b,
{
    if a < b {
        assert(ids.contains(a));
    } else if b < a {
        assert(ids.contains(b));
    }
}

/// A table whose frames changed only in ways that hv-spec doesn't see, such as when an address
/// space that failed to be created took a frame and gave it back, refines the same state.
pub(super) proof fn lemma_frames_kept<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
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

/// A table whose root domain changed only in ways that hv-spec doesn't see, as when its IOMMUs'
/// fault records were taken, is well formed, and represents the same states.
pub(super) proof fn lemma_faults_taken<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
)
    requires
        before.wf(),
        after.root.iommu.wf(),
        after.root.iommu.view() == before.root.iommu.view(),
        after.root.iommu.hidden() == before.root.iommu.hidden(),
        after.root.iommu.stale() == before.root.iommu.stale(),
        after.root == (Root { iommu: after.root.iommu, ..before.root }),
        after == (Partitions { root: after.root, ..before }),
    ensures
        after.wf(),
        forall|s: State| #[trigger] before.represents(s) ==> after.represents(s),
{
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(
        q,
    ).space.tables().disjoint(after.vps.metadata(q)) by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
    }
    assert forall|f: Frame|
        #![trigger after.frames@[f]]
        after.frames@.contains_key(f) && after.frames@[f] is HvPool implies after.hides(f) by {
        assert(before.frames@[f] == after.frames@[f]);
    }
    assert forall|s: State| #[trigger] before.represents(s) implies after.represents(s) by {
        assert forall|q: PartitionId| #[trigger] after.live(q) implies s.partitions[q]
            == after.child_view(q) by {
            assert(before.live(q));
        }
        assert forall|q: PartitionId| q != ROOT implies (#[trigger] s.partitions.contains_key(q)
            <==> after.live(q)) by {
            assert(after.live(q) == before.live(q));
        }
    }
}

/// A new child in a free slot makes the table refine the state after CreatePartition, once the
/// pool frame of its root table is counted, and its identifier is unused.
pub(super) proof fn lemma_create<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    id: PartitionId,
)
    requires
        before.refines(pre),
        0 < id < before.children@.len(),
        !before.live(id),
        after.frames.wf(),
        after.root == before.root,
        after.pending == before.pending,
        after.cpus.last() == before.cpus.last() + 1,
        after.cpus.generation(id) == Some(after.cpus.last()),
        !after.cpus.pending(id),
        forall|q: nat| q != id ==> #[trigger] after.cpus.generation(q) == before.cpus.generation(q),
        forall|q: nat| q != id ==> #[trigger] after.cpus.pending(q) == before.cpus.pending(q),
        after.children@ == before.children@.update(id as int, after.children@[id as int]),
        after.live(id),
        after.child(id).phase == Phase::Setup,
        after.child(id).tsc_offset is None,
        after.child(id).space.wf(),
        after.child(id).space.view().is_empty(),
        after.child(id).space.large().is_empty(),
        retabled(before.frames@, after.frames@, id, Set::empty(), after.child(id).space.tables()),
        rephased(before.vps, after.vps, id, Some(hv_spec::state::Phase::Setup)),
    ensures
        output(pre, Call::CreatePartition, Output::Partition { id }),
        pool_moves(create(pre, id), State { frames: after.frames@, ..create(pre, id) }),
        after.refines(State { frames: after.frames@, ..create(pre, id) }),
{
    let post = State { frames: after.frames@, ..create(pre, id) };
    let tables = after.child(id).space.tables();
    lemma_retabled_hides(before, after, id, Set::empty(), tables);
    assert(before.vps.vps(id).is_empty());
    assert(after.vps.vps(id) =~= Map::empty());
    assert(after.vps.metadata(id) =~= Set::empty());
    assert(after.metadata(id) =~= tables);
    assert forall|q: PartitionId| #[trigger] after.live(q) == (before.live(q) || q == id) by {}
    assert forall|q: PartitionId| #[trigger] after.vps.phase(q) == after.phase(q) by {
        if q != id {
            assert(before.vps.phase(q) == before.phase(q));
        }
    }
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
pub(super) proof fn lemma_finalize<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    p: PartitionId,
)
    requires
        before.refines(pre),
        before.live(p),
        before.child(p).phase == Phase::Setup,
        after.frames == before.frames,
        after.root == before.root,
        after.cpus == before.cpus,
        after.pending == before.pending,
        after.children@ == before.children@.update(p as int, after.children@[p as int]),
        after.live(p),
        after.child(p).phase == Phase::Finalized,
        after.child(p).space == before.child(p).space,
        after.child(p).tsc_offset == before.child(p).tsc_offset,
        rephased(before.vps, after.vps, p, Some(hv_spec::state::Phase::Finalized)),
    ensures
        valid(pre, Call::FinalizePartition { partition: p }),
        after.refines(finalize(pre, p)),
{
    let post = finalize(pre, p);
    assert forall|q: PartitionId| #[trigger] after.live(q) == before.live(q) by {}
    assert forall|q: PartitionId| #[trigger] after.vps.phase(q) == after.phase(q) by {
        if q != p {
            assert(before.vps.phase(q) == before.phase(q));
        }
    }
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

/// Setting the TSC offset of child `p`, which is in setup, makes the table refine the state after
/// SetPartitionProperty.
pub(super) proof fn lemma_set_property<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    p: PartitionId,
    value: int,
)
    requires
        before.refines(pre),
        abi_properties(),
        before.live(p),
        before.child(p).phase == Phase::Setup,
        after.frames == before.frames,
        after.root == before.root,
        after.cpus == before.cpus,
        after.pending == before.pending,
        after.children@ == before.children@.update(p as int, after.children@[p as int]),
        after.live(p),
        after.child(p).phase == before.child(p).phase,
        after.child(p).space == before.child(p).space,
        after.child(p).tsc_offset == Some(value as u64),
        after.vps == before.vps,
        0 <= value < 0x1_0000_0000_0000_0000,
    ensures
        valid(pre, Call::SetProperty { partition: p, prop: TSC_OFFSET as nat, value }),
        after.refines(set_property(pre, p, TSC_OFFSET as nat, value)),
{
    let post = set_property(pre, p, TSC_OFFSET as nat, value);
    assert(property_valid(TSC_OFFSET as nat, value));
    assert(post.partitions[p].props =~= props(Some(value as u64)));
    assert forall|q: PartitionId| #[trigger] after.live(q) == before.live(q) by {}
    assert forall|q: PartitionId| #[trigger] after.vps.phase(q) == after.phase(q) by {
        assert(before.vps.phase(q) == before.phase(q));
    }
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

/// Deleting child `p`, which maps nothing, once every CPU has retired `p`'s tags, makes the table
/// refine the state after DeletePartition: `p`'s tables were all of its metadata, and they're free
/// pool frames again.
pub(super) proof fn lemma_delete<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    child: Child<A>,
    pre: State,
    p: PartitionId,
)
    requires
        before.refines(pre),
        inv(pre),
        before.live(p),
        child == before.child(p),
        child.space.view().is_empty(),
        after.frames.wf(),
        after.root == before.root,
        after.cpus.last() == before.cpus.last(),
        forall|q: nat| #[trigger]
            after.cpus.generation(q) == if q == p {
                None
            } else {
                before.cpus.generation(q)
            },
        forall|q: nat| #[trigger] after.cpus.pending(q) == before.cpus.pending(q),
        after.pending == before.pending,
        after.children@ == before.children@.update(p as int, None),
        retabled(before.frames@, after.frames@, p, child.space.tables(), Set::empty()),
        rephased(before.vps, after.vps, p, None),
        before.vps.vps(p).is_empty(),
    ensures
        valid(pre, Call::DeletePartition { partition: p }),
        after.refines(delete(pre, p)),
{
    let post = delete(pre, p);
    let tables = child.space.tables();
    assert(before.vps.metadata(p) =~= Set::empty());
    assert(before.metadata(p) =~= tables);
    assert(pool_of(before.frames@, p) == tables);
    lemma_retabled_hides(before, after, p, tables, Set::empty());
    assert(pre.aspace(p) =~= Map::empty());
    assert forall|q: PartitionId| #[trigger] after.live(q) == (before.live(q) && q != p) by {}
    assert forall|q: PartitionId| #[trigger] after.vps.phase(q) == after.phase(q) by {
        if q != p {
            assert(before.vps.phase(q) == before.phase(q));
        }
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
        if q == p {
            assert(pool_of(after.frames@, q) =~= Set::empty());
        } else {
            assert forall|f: Frame| #[trigger]
                pool_of(after.frames@, q).contains(f) == pool_of(before.frames@, q).contains(f) by {
                if tables.contains(f) {
                    assert(pool_of(before.frames@, p).contains(f));
                }
            }
            assert(pool_of(after.frames@, q) =~= pool_of(before.frames@, q));
        }
    }
    assert(post.frames =~= after.frames@);
    assert(post.domains =~= pre.domains);
    assert(post.devices =~= pre.devices);
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] post.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(pre.partitions.contains_key(q) <==> before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies post.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
        assert(after.child(q) == before.child(q));
    }
}

/// When only frames that join partition `p`'s tables from the free pool, or leave them for it,
/// change, the root's maps still hide every pool frame.
pub(super) proof fn lemma_retabled_hides<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    p: PartitionId,
    from: Set<Frame>,
    to: Set<Frame>,
)
    requires
        before.wf(),
        after.root == before.root,
        from <= pool_of(before.frames@, p),
        retabled(before.frames@, after.frames@, p, from, to),
    ensures
        forall|f: Frame|
            #![trigger after.frames@[f]]
            after.frames@.contains_key(f) && after.frames@[f] is HvPool ==> after.hides(f),
{
    assert forall|f: Frame|
        #![trigger after.frames@[f]]
        after.frames@.contains_key(f) && after.frames@[f] is HvPool implies after.hides(f) by {
        if from.contains(f) {
            assert(pool_of(before.frames@, p).contains(f));
        }
        assert(before.frames@[f] is HvPool);
    }
}

/// A frame is a VP's run page exactly when it's in the run page of one of the VP directory's VPs:
/// only children have VPs there, and v0's root VPs have no run pages.
pub(super) proof fn lemma_run_pages<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t: Partitions<A, S, E, I, V>,
    s: State,
)
    requires
        t.refines_reps(s),
    ensures
        forall|h: Frame| #[trigger]
            s.in_run_page(h) == exists|p: nat, i: nat|
                #![trigger t.vps.vps(p)[i].run_page.contains(h)]
                t.vps.vps(p).contains_key(i) && t.vps.vps(p)[i].run_page.contains(h),
{
    assert forall|h: Frame| #[trigger]
        s.in_run_page(h) == exists|p: nat, i: nat|
            #![trigger t.vps.vps(p)[i].run_page.contains(h)]
            t.vps.vps(p).contains_key(i) && t.vps.vps(p)[i].run_page.contains(h) by {
        if s.in_run_page(h) {
            let v = choose|v: VpRef|
                #![trigger s.vp(v).run_page.contains(h)]
                s.has_vp(v) && s.vp(v).run_page.contains(h);
            if v.partition != ROOT {
                assert(s.partitions[v.partition] == t.child_view(v.partition));
                assert(t.vps.vps(v.partition)[v.index].run_page.contains(h));
            }
        }
        if exists|p: nat, i: nat|
            #![trigger t.vps.vps(p)[i].run_page.contains(h)]
            t.vps.vps(p).contains_key(i) && t.vps.vps(p)[i].run_page.contains(h) {
            let (p, i) = choose|p: nat, i: nat|
                #![trigger t.vps.vps(p)[i].run_page.contains(h)]
                t.vps.vps(p).contains_key(i) && t.vps.vps(p)[i].run_page.contains(h);
            assert(t.live(p));
            assert(s.partitions[p] == t.child_view(p));
            assert(s.vp(VpRef { partition: p, index: i }).run_page.contains(h));
        }
    }
}

} // verus!
