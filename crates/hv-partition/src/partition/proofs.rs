// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::policy::{
    HYPERCALL_PAGE_MSRS, MSR_GUEST_OS_ID, MSR_HYPERCALL, MSR_REFERENCE_TSC,
};
use hv_mm::table::PARTITIONS;
use hv_spec::env::invalidate;
use hv_spec::exit::proofs::{lemma_exit, lemma_part_update};
use hv_spec::exit::time::tsc_page_write_valid;
use hv_spec::exit::{Exit, ExitInfo, exit, page_write_valid, wrmsr_value};
use hv_spec::hypercall::fast_path::{count, has};
use hv_spec::hypercall::partition::{
    create, delete, finalize, has_room, property_valid, set_property,
};
use hv_spec::hypercall::{Call, Output, output, valid};
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::proofs::lemma_running;
use hv_spec::state::{
    FrameState, HypercallPage, Partition, Platform, State, hidden_pages, root_domain, root_space,
};
use hv_spec::system::lock::proofs::calls::{lemma_invalidate_alike, lemma_page_alike};
use hv_spec::system::lock::proofs::{lemma_alike_trans, lemma_runs_alike};
use hv_spec::system::lock::{guarded_alike, partition_alike, runs_unlocked};
use hv_spec::system::proofs::{lemma_next, lemma_runs_inv};
use hv_spec::system::{Step, init, next, runs};
use vstd::arithmetic::power2::{lemma2_to64, pow2};
use vstd::prelude::*;

use super::spec::*;
use super::*;
use crate::ports::spec::{pool_of, retabled, stage_b};

verus! {

/// A platform with the fast paths that hv has at its TSC's frequency (`fast_paths_at`) meets
/// hv-spec's `inv_platform` for them: they're among hv-abi's, and hv has reference time only where
/// the TSC runs faster than 10 MHz. So hv-spec's initial states include the composition's, which
/// takes the frequency that boot calibrated, as discovery's leaf 4000_0005h reports it.
pub proof fn lemma_fast_paths_platform(platform: Platform)
    requires
        platform.fast_paths == fast_paths_at(platform.tsc_frequency),
    ensures
        platform.fast_paths < pow2(count()),
        has(platform, 4) ==> 10_000_000 < platform.tsc_frequency,
{
    lemma2_to64();
    assert(count() == 6);
}

/// `retyped`, the state that `retype_root` refines after the root's MTRR write, is a run of two of
/// hv-spec's `Invalidate` steps of the root, so it keeps hv-spec's invariant. The run loop's
/// induction takes that of the MTRR write's hold of the table's lock, whose `kept` the call
/// ensures (docs/composition.md, "T4 for the caches that the CPUs really hold").
pub proof fn lemma_retyped_run(pre: State)
    requires
        inv(pre),
        pre.partitions.contains_key(ROOT),
    ensures
        runs(
            pre,
            seq![Step::Invalidate { partition: ROOT }, Step::Invalidate { partition: ROOT }],
            retyped(pre),
        ),
        inv(retyped(pre)),
{
    let steps = seq![Step::Invalidate { partition: ROOT }, Step::Invalidate { partition: ROOT }];
    let a = pre.aspace(ROOT);
    let mid = pre.shrunk(ROOT, a);
    let post = retyped(pre);
    assert(next(pre, mid, steps[0]));
    assert(mid.aspace(ROOT) == a);
    let mid2 = mid.shrunk(ROOT, mid.aspace(ROOT));
    // `invalidated`'s map is a closure, which the two sides build apart.
    assert(post.cpus =~= mid2.cpus);
    assert(post == mid2);
    assert(invalidate(mid, post, ROOT));
    let rest = steps.drop_first();
    assert(next(mid, post, rest[0]));
    assert(rest.drop_first() =~= Seq::<Step>::empty());
    assert(runs(post, rest.drop_first(), post));
    assert(runs(mid, rest, post));
    assert(runs(pre, steps, post));
    lemma_runs_inv(pre, steps, post);
}

/// The root's MTRR write leaves the machine's state alike the call's, `retyped(view)`, in what the
/// table's lock guards, if the hold found it alike `view`. The machine takes the write's two
/// `Invalidate` steps, from `s` to `s1` and from `s2` to `t`, and between them steps of the other
/// CPUs, which don't need the lock.
pub proof fn lemma_retyped_alike(
    view: State,
    s: State,
    s1: State,
    steps: Seq<Step>,
    s2: State,
    t: State,
)
    requires
        view.partitions.contains_key(ROOT),
        guarded_alike(view, s),
        inv(s),
        next(s, s1, Step::Invalidate { partition: ROOT }),
        runs_unlocked(s1, steps, s2),
        next(s2, t, Step::Invalidate { partition: ROOT }),
    ensures
        guarded_alike(retyped(view), t),
        inv(t),
{
    let mid = view.shrunk(ROOT, view.aspace(ROOT));
    let mid2 = mid.shrunk(ROOT, mid.aspace(ROOT));
    assert(mid.aspace(ROOT) == view.aspace(ROOT));
    // As in `lemma_retyped_run`: `invalidated`'s map is a closure, which the two sides build apart.
    assert(retyped(view).cpus =~= mid2.cpus);
    assert(retyped(view) == mid2);
    lemma_invalidate_alike(view, mid, s, s1, ROOT);
    lemma_next(s, s1, Step::Invalidate { partition: ROOT });
    lemma_runs_alike(s1, steps, s2);
    lemma_alike_trans(mid, s1, s2);
    lemma_invalidate_alike(mid, mid2, s2, t, ROOT);
    lemma_next(s2, t, Step::Invalidate { partition: ROOT });
}

/// A child's WRMSR of one of its pages' MSRs leaves the machine's state alike the call's, in what
/// the table's lock guards, if the hold found it alike `view`. hv makes the write on the view, from
/// `view` to `post`, as `Partitions::write_page_msr` ensures, which returns `taken`, whether the
/// child takes the value. The machine takes hv-spec's exit of the VP that CPU `c` runs, from `s` to
/// `t`, with the value that hv took from that VP's registers. `post` keeps hv-spec's invariant,
/// which the next call's contract asks for.
pub proof fn lemma_page_write_alike(
    view: State,
    post: State,
    taken: bool,
    s: State,
    t: State,
    c: CpuId,
    msr: u32,
    tsc: nat,
    info: ExitInfo,
)
    requires
        inv(view),
        guarded_alike(view, s),
        inv(s),
        s.running(c).partition != ROOT,
        msr == MSR_GUEST_OS_ID || msr == MSR_HYPERCALL || msr == MSR_REFERENCE_TSC,
        exit(s, t, c, Exit::Msr { msr: msr as nat, write: true, tsc }, info),
        ({
            let p = s.running(c).partition;
            let value = wrmsr_value(s.vp(s.running(c)).regs);
            let part = view.partitions[p];
            let page = part.hypercall_page;
            &&& taken == if msr == MSR_GUEST_OS_ID {
                true
            } else if msr == MSR_HYPERCALL {
                page_write_valid(part, value)
            } else {
                tsc_page_write_valid(part, value)
            }
            &&& post == if taken {
                view.with_partition(
                    p,
                    Partition {
                        hypercall_page: if msr == MSR_GUEST_OS_ID {
                            HypercallPage { guest_os_id: value, ..page }
                        } else if msr == MSR_HYPERCALL {
                            HypercallPage { msr: value, ..page }
                        } else {
                            HypercallPage { reference_tsc: value, ..page }
                        },
                        ..part
                    },
                )
            } else {
                view
            }
        }),
    ensures
        guarded_alike(post, t),
        inv(post),
        inv(t),
{
    let p = s.running(c).partition;
    let part = view.partitions[p];
    let x = Exit::Msr { msr: msr as nat, write: true, tsc };
    lemma_running(s, c);
    lemma_exit(s, t, c, x, info);
    lemma_page_alike(view, s, t, c, x, info);
    assert(partition_alike(p, part, s.partitions[p]));
    // The exit and the call decide by the same address space and the same page, and set the same.
    policy::proofs::lemma_msr_pair(0, HYPERCALL_PAGE_MSRS);
    let page = t.partitions[p].hypercall_page;
    assert(post.partitions[p] == Partition { hypercall_page: page, ..part });
    assert(post.partitions =~= view.with_partition(p, post.partitions[p]).partitions);
    lemma_part_update(view, p, post.partitions[p]);
}

/// The table that `new` builds, with every slot empty, refines the initial states with its frames,
/// the root's space and identity domain on their platform as its EPT and identity domain, and its
/// generations, where only the root has one.
pub(super) proof fn lemma_new<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t: Partitions<A, S, E, I, V>,
    s: State,
)
    requires
        init(s),
        t.frames.wf(),
        t.frames@ == s.frames,
        t.root.ept.wf(),
        t.frames@.contains_key(t.root.ept.root_table()),
        t.frames@[t.root.ept.root_table()] is Hv,
        forall|f: Frame| #[trigger]
            t.root.ept.reserve().contains(f) ==> t.frames@.contains_key(f) && t.frames@[f] is Hv,
        forall|f: Frame| #[trigger]
            t.root.iommu.reserve().contains(f) ==> t.frames@.contains_key(f) && t.frames@[f] is Hv,
        t.root.iommu.wf(),
        t.root.ept.view() == root_space(t.frames@, s.platform),
        t.root.iommu.view() == root_domain(t.frames@, s.platform),
        t.root.iommu.stale().is_empty(),
        !t.root.drain,
        s.last_gen == t.cpus.last(),
        s.partitions[ROOT].ept_gen == t.cpus.generation(ROOT)->0,
        s.cpus.dom() == Set::<nat>::range(0, t.vps.cpus()),
        forall|p: nat| #[trigger] t.cpus.generation(p) is Some <==> p == ROOT,
        forall|p: nat| !#[trigger] t.cpus.pending(p),
        t.pending is None,
        1 <= t.children@.len() <= PARTITIONS,
        forall|i: int| 0 <= i < t.children@.len() ==> t.children@[i] is None,
        t.caches_safe(),
        s.platform.partition_cap == t.children@.len(),
        s.platform.fast_paths == fast_paths_at(t.tsc_hz as nat),
        s.platform.tsc_frequency == t.tsc_hz as nat,
        s.platform.apic == t.apic,
        s.platform.enterable == t.vps.enterable(),
        t.vps.wf(),
        t.vps.held() is None,
        forall|p: nat| #[trigger] t.vps.phase(p) is None,
        forall|p: nat| #[trigger] t.vps.vps(p).is_empty(),
        forall|p: nat| #[trigger] t.vps.metadata(p).is_empty(),
        A::bound() <= V::nested_bound(),
    ensures
        t.refines(s),
{
    assert(counted(t.children@)) by {
        reveal(counted);
    }
    assert(staged(s.platform, t.apic)) by {
        reveal(staged);
    }
    assert forall|p: PartitionId| #[trigger] pool_of(t.frames@, p) == t.metadata(p) by {
        assert(pool_of(t.frames@, p) =~= Set::empty());
    }
    assert forall|p: PartitionId| #[trigger] t.vps.phase(p) == t.phase(p) by {}
    assert forall|p: PartitionId, i: nat|
        #![trigger t.vps.vps(p)[i]]
        t.vps.vps(p).contains_key(i) implies t.vps.vps(p)[i].run is Idle && i
        < crate::ports::vps::MAX_VPS && stage_b(t.vps.vps(p)[i]) == t.child(p).apic by {
        assert(t.vps.vps(p).dom().is_empty());
    }
    assert forall|p: PartitionId| p != ROOT implies (#[trigger] s.partitions.contains_key(p)
        <==> t.live(p)) by {
        assert(s.partitions.dom() == set![ROOT]);
    }
    assert(s.domains.dom() == set![ROOT_DOMAIN]);
}

/// A platform with `new`'s frame of all ones `ones`, ECAM frame `ecam`, and hidden functions
/// `hidden` has the root space and identity domain of `boot_platform`'s, which read only those.
pub(super) proof fn lemma_boot_platform(
    frames: Map<Frame, FrameState>,
    p: Platform,
    ones: Option<u64>,
    ecam: Option<u64>,
    hidden: Seq<u16>,
)
    requires
        p.ones == frame_of(ones),
        p.ecam == frame_of(ecam),
        p.root_intercepts.hidden == hidden.map_values(|d: u16| d as nat),
    ensures
        root_space(frames, p) == root_space(frames, boot_platform(ones, ecam, hidden)),
        root_domain(frames, p) == root_domain(frames, boot_platform(ones, ecam, hidden)),
{
    assert(hidden_pages(p) == hidden_pages(boot_platform(ones, ecam, hidden)));
}

/// The platform of a state that the table refines runs stage B partitions exactly if the table
/// takes them (`staged`).
pub(super) proof fn lemma_staged<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t: Partitions<A, S, E, I, V>,
    s: State,
)
    requires
        t.refines(s),
    ensures
        s.platform.apic == t.apic,
{
    reveal(staged);
}

/// Once every slot is live, the table represents as many partitions as its capacity, which is
/// the cap: hv has no room for another (`has_room`), so CreatePartition isn't valid.
pub(super) proof fn lemma_full<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t: Partitions<A, S, E, I, V>,
    s: State,
)
    requires
        t.refines(s),
        forall|p: nat| 0 < p < t.children@.len() ==> #[trigger] t.live(p),
    ensures
        !has_room(s),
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
/// cap: hv has room for another, so CreatePartition is valid, with the stage B flag `apic` where
/// the platform runs stage B partitions.
pub(super) proof fn lemma_room<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t: Partitions<A, S, E, I, V>,
    s: State,
    i: nat,
    apic: bool,
)
    requires
        t.refines(s),
        0 < i < t.children@.len(),
        !t.live(i),
        apic ==> s.platform.apic,
    ensures
        valid(s, Call::CreatePartition { apic }),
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
        after.caches_safe(),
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
        after.root.iommu.reserve() == before.root.iommu.reserve(),
        after.root.iommu.view() == before.root.iommu.view(),
        after.root.iommu.hidden() == before.root.iommu.hidden(),
        after.root.iommu.stale() == before.root.iommu.stale(),
        after.root == (Root { iommu: after.root.iommu, ..before.root }),
        after == (Partitions { root: after.root, ..before }),
    ensures
        after.wf(),
        forall|s: State| #[trigger] before.represents(s) ==> after.represents(s),
        before.caches_safe() ==> after.caches_safe(),
{
    if before.caches_safe() {
        lemma_caches_kept(before, after);
    }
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

/// A new child in a free slot, a stage B one if `apic`, makes the table refine the state after
/// CreatePartition, once the pool frame of its root table is counted, and its identifier is unused.
pub(super) proof fn lemma_create<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    id: PartitionId,
    apic: bool,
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
        counted(after.children@),
        after.live(id),
        after.child(id).phase == Phase::Setup,
        after.child(id).tsc_offset is None,
        after.child(id).apic_frequency == 0,
        after.child(id).apic == apic,
        !after.child(id).flush,
        after.child(id).space.wf(),
        after.child(id).space.view().is_empty(),
        after.child(id).space.large().is_empty(),
        retabled(before.frames@, after.frames@, id, Set::empty(), after.child(id).space.tables()),
        after.caches_safe(),
        rephased(before.vps, after.vps, id, Some(hv_spec::state::Phase::Setup)),
        after.tsc_hz == before.tsc_hz,
        after.apic == before.apic,
        after.vps.tsc_offset(id) == 0,
        after.vps.msrs(id) is None,
        after.vps.hypercall_page(id) == (HypercallPage {
            guest_os_id: 0,
            msr: 0,
            reference_tsc: 0,
        }),
    ensures
        output(pre, Call::CreatePartition { apic }, Output::Partition { id }),
        pool_moves(create(pre, id, apic), State { frames: after.frames@, ..create(pre, id, apic) }),
        after.refines(State { frames: after.frames@, ..create(pre, id, apic) }),
{
    let post = State { frames: after.frames@, ..create(pre, id, apic) };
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
        counted(after.children@),
        after.live(p),
        after.child(p).phase == Phase::Finalized,
        after.child(p).space == before.child(p).space,
        after.child(p).tsc_offset == before.child(p).tsc_offset,
        after.child(p).apic_frequency == before.child(p).apic_frequency,
        after.child(p).apic == before.child(p).apic,
        after.child(p).flush == before.child(p).flush,
        hv_spec::hypercall::fast_path::needs_met(pre.partitions[p]),
        hv_spec::abi::apic::ids_unique(pre.partitions[p]),
        after.caches_safe(),
        rephased(before.vps, after.vps, p, Some(hv_spec::state::Phase::Finalized)),
        after.tsc_hz == before.tsc_hz,
        after.apic == before.apic,
        after.vps.tsc_offset(p) == before.vps.tsc_offset(p),
        after.vps.msrs(p) == before.vps.msrs(p),
        after.vps.hypercall_page(p) == before.vps.hypercall_page(p),
    ensures
        valid(pre, Call::FinalizePartition { partition: p }),
        after.refines(finalize(pre, p)),
{
    let post = finalize(pre, p);
    assert(pre.partitions[p] == before.child_view(p));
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

/// Setting property `prop` of child `p`, which is in setup, to `value`, makes the table refine the
/// state after SetPartitionProperty: the TSC offset, or the frequency of the APIC timers of a stage
/// B child without a VP.
pub(super) proof fn lemma_set_property<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    p: PartitionId,
    prop: u32,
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
        counted(after.children@),
        after.live(p),
        after.child(p).phase == before.child(p).phase,
        after.child(p).space == before.child(p).space,
        after.child(p).apic == before.child(p).apic,
        after.child(p).flush == before.child(p).flush,
        after.vps.wf(),
        after.vps.cpus() == before.vps.cpus(),
        after.vps.enterable() == before.vps.enterable(),
        after.tsc_hz == before.tsc_hz,
        after.apic == before.apic,
        forall|q: nat| #[trigger] after.vps.phase(q) == before.vps.phase(q),
        forall|q: nat| #[trigger] after.vps.vps(q) == before.vps.vps(q),
        forall|q: nat| #[trigger] after.vps.metadata(q) == before.vps.metadata(q),
        after.vps.held() == before.vps.held(),
        forall|q: nat| q != p ==> #[trigger] after.vps.tsc_offset(q) == before.vps.tsc_offset(q),
        forall|q: nat| #[trigger] after.vps.msrs(q) == before.vps.msrs(q),
        forall|q: nat| #[trigger] after.vps.hypercall_page(q) == before.vps.hypercall_page(q),
        0 <= value < 0x1_0000_0000_0000_0000,
        if prop == APIC_FREQUENCY {
            &&& before.child(p).apic
            &&& before.vps.vps(p).is_empty()
            &&& value < before.tsc_hz
            &&& after.child(p).apic_frequency == value
            &&& after.child(p).tsc_offset == before.child(p).tsc_offset
            &&& after.vps.tsc_offset(p) == before.vps.tsc_offset(p)
        } else {
            &&& prop == TSC_OFFSET
            &&& after.child(p).apic_frequency == before.child(p).apic_frequency
            &&& after.child(p).tsc_offset == Some(value as u64)
            &&& after.vps.tsc_offset(p) == value
        },
        after.caches_safe(),
    ensures
        valid(pre, Call::SetProperty { partition: p, prop: prop as nat, value }),
        after.refines(set_property(pre, p, prop as nat, value)),
{
    let post = set_property(pre, p, prop as nat, value);
    assert(pre.partitions[p] == before.child_view(p));
    assert(property_valid(pre, p, prop as nat, value));
    assert(post.partitions[p].props =~= props(
        after.child(p).tsc_offset,
        after.child(p).apic_frequency,
    ));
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
        counted(after.children@),
        retabled(before.frames@, after.frames@, p, child.space.tables(), Set::empty()),
        after.caches_safe(),
        rephased(before.vps, after.vps, p, None),
        after.tsc_hz == before.tsc_hz,
        after.apic == before.apic,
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

/// A table whose quarantine and pending invalidation are another's, with its quarantined frames
/// as they were, keeps them quarantined.
pub(super) proof fn lemma_quarantine_kept<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>)
    requires
        before.quarantines(),
        after.quarantine == before.quarantine,
        after.pending == before.pending,
        forall|f: Frame| #[trigger]
            before.quarantine@.contains_key(f) ==> after.frames@.contains_key(f) && after.frames@[f]
                == before.frames@[f],
    ensures
        after.quarantines(),
{
}

/// A table whose quarantine and pending invalidation are another's, with its quarantined frames
/// as they were, whose root keeps its EPT and generation, and whose children keep their address
/// spaces and generations, some of them going away, keeps what the CPUs may walk safe, once the
/// root stays flushed where it was, the IOTLBs cache no frame that they didn't, and no frame holds
/// metadata that didn't.
pub(super) proof fn lemma_caches_kept<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
)
    requires
        before.caches_safe(),
        after.quarantine == before.quarantine,
        after.pending == before.pending,
        forall|f: Frame| #[trigger]
            before.quarantine@.contains_key(f) ==> after.frames@.contains_key(f) && after.frames@[f]
                == before.frames@[f],
        after.root.ept == before.root.ept,
        after.generation(ROOT) == before.generation(ROOT),
        before.cpus.last() <= after.cpus.last(),
        forall|p: PartitionId| #[trigger]
            after.live(p) ==> before.live(p) && after.child(p).space == before.child(p).space
                && after.generation(p) == before.generation(p),
        after.history == before.history,
        after.from == before.from,
        after.root_flushed == before.root_flushed,
        after.released == before.released,
        forall|f: Frame| #[trigger]
            after.root.iommu.stale().contains(f) ==> before.root.iommu.stale().contains(f),
        forall|f: Frame| #[trigger]
            holds_metadata(after.frames@, f) ==> holds_metadata(before.frames@, f),
    ensures
        after.caches_safe(),
{
    lemma_quarantine_kept(before, after);
    coverage::lemma_covers_kept(before, after);
    pool_side::lemma_hidden_kept(before, after);
    super::o1::table::lemma_discs_kept(before, after);
    super::o1::release::lemma_unreached_kept(before, after);
    super::o1::drops::lemma_drops_kept(before, after);
}

/// With no invalidation pending, no frame is quarantined.
pub(super) proof fn lemma_none_quarantined<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(t: Partitions<A, S, E, I, V>)
    requires
        t.caches_safe(),
        t.pending is None,
    ensures
        t.quarantine@ == Map::<Frame, PartitionId>::empty(),
{
    assert(t.quarantine@ =~= Map::empty());
}

/// The frames that leave partition `p`'s tables, which `from` holds and `to` doesn't, join the
/// quarantine with `p`. Once they're free in `frames`, with the quarantined ones as they were,
/// each frame of the quarantine is free, and `p`'s or the pending invalidation's partition's.
pub(super) proof fn lemma_unlinked<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    frames: Map<Frame, FrameState>,
    p: PartitionId,
    from: Set<Frame>,
    to: Set<Frame>,
)
    requires
        before.caches_safe(),
        forall|f: Frame| #[trigger]
            before.quarantine@.contains_key(f) ==> frames.contains_key(f) && frames[f]
                == before.frames@[f],
        forall|f: Frame|
            from.contains(f) && !to.contains(f) ==> frames.contains_key(f) && #[trigger] frames[f]
                == (FrameState::HvPool { user: None }),
    ensures
        forall|f: Frame| #[trigger]
            unlink(before.quarantine@, p, from, to).contains_key(f) ==> {
                &&& frames.contains_key(f)
                &&& frames[f] == (FrameState::HvPool { user: None })
                &&& unlink(before.quarantine@, p, from, to)[f] == p || pends(
                    before.pending,
                    unlink(before.quarantine@, p, from, to)[f],
                )
            },
{
}

/// Once `pend` leaves partition `p`'s invalidation pending after a rep whose quarantine `q`, with
/// `pending` the invalidation pending then, held only free frames, each `p`'s or `pending`'s
/// partition's, they stay quarantined: the invalidation that `pend` carried out first, if any,
/// released its partition's frames.
pub(super) proof fn lemma_pended<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    q: Map<Frame, PartitionId>,
    pending: Option<u16>,
    p: u16,
    after: Partitions<A, S, E, I, V>,
)
    requires
        forall|f: Frame| #[trigger]
            q.contains_key(f) ==> {
                &&& after.frames@.contains_key(f)
                &&& after.frames@[f] == (FrameState::HvPool { user: None })
                &&& q[f] == p as nat || pends(pending, q[f])
            },
        after.pending == Some(p),
        after.quarantine@ == pended(q, pending, p),
    ensures
        after.quarantines(),
{
}

/// Once the pending invalidation is done, the table refines what it refined: the generations are
/// as they were, the quarantine released the frames that waited for it, all of them, and the
/// root is flushed at its generation.
pub(super) proof fn lemma_finished<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    s: State,
)
    requires
        before.refines_reps(s),
        after.frames == before.frames,
        after.children == before.children,
        after.root == before.root,
        after.vps == before.vps,
        after.tsc_hz == before.tsc_hz,
        after.apic == before.apic,
        after.pending is None,
        after.cpus.last() == before.cpus.last(),
        forall|q: nat| #[trigger] after.cpus.generation(q) == before.cpus.generation(q),
        forall|q: nat| !#[trigger] after.cpus.pending(q),
        after.quarantine@ == match before.pending {
            Some(p) => released(before.quarantine@, p as nat),
            None => before.quarantine@,
        },
        after.released@ == match before.pending {
            Some(p) => before.releasing(p as nat),
            None => before.released@,
        },
        after.history == before.history,
        after.from == before.from,
        after.root_flushed() == after.generation(ROOT),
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
    assert forall|f: Frame| !#[trigger] after.quarantine@.contains_key(f) by {
        if before.quarantine@.contains_key(f) {
            assert(pends(before.pending, before.quarantine@[f]));
        }
    }
    coverage::lemma_covers_kept(before, after);
    pool_side::lemma_hidden_kept(before, after);
    super::o1::table::lemma_discs_kept(before, after);
    super::o1::release::lemma_unreached_kept(before, after);
    super::o1::drops::lemma_drops_finished(before, after);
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
