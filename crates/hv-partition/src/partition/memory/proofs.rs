// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_mm::frames::spec::moved;
use hv_spec::hypercall::memory::proofs::lemma_large;
use hv_spec::hypercall::memory::{
    frees, in_page, large_page, map, map_large, maps_any, protect, protect_large, unmap,
    unmap_large,
};
use hv_spec::hypercall::rep::{rep_effect, rep_ok};
use hv_spec::hypercall::{Output, Rep};
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::{FrameState, State};
use vstd::prelude::*;

use super::super::proofs::lemma_retabled_hides;
use super::super::spec::{counted, large_frames_reason, pool_moves, run_pages};
use super::*;
use crate::ports::spec::{large_base, large_pages, large_range, pool_of, retabled};

verus! {

/// A map rep that maps guest frame `g` of child `p` to frame `f`, which was the root's alone,
/// refines hv-spec's map: the frame is shared with `p`, and `p`'s tables changed only by taking
/// pool frames.
pub(super) proof fn lemma_mapped<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    mid: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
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
        mid.vps == before.vps,
        mid.tsc_hz == before.tsc_hz,
        mid.apic == before.apic,
        mid.children@ == before.children@.update(p as int, mid.children@[p as int]),
        counted(mid.children@),
        mid.live(p),
        mid.child(p).phase == before.child(p).phase,
        mid.child(p).tsc_offset == before.child(p).tsc_offset,
        mid.child(p).apic_frequency == before.child(p).apic_frequency,
        mid.child(p).apic == before.child(p).apic,
        mid.child(p).flush == before.child(p).flush,
        mid.child(p).space.wf(),
        mid.child(p).space.large() == before.child(p).space.large(),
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
        after.vps == mid.vps,
        after.tsc_hz == mid.tsc_hz,
        after.apic == mid.apic,
        moved(
            mid.frames@,
            after.frames@,
            f,
            FrameState::Root,
            FrameState::Shared { child: p },
            shared,
        ),
        after.caches_safe(),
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

/// The frames of a large map from frame `f` on give the reason of the first of them that isn't the
/// root's alone and in no VP's run page, the `k`-th: InUse if it's shared or in a run page, and
/// Access otherwise.
pub(super) proof fn lemma_large_frames_reason(s: State, f: Frame, k: nat)
    requires
        k < LARGE_PAGE_FRAMES,
        forall|h: nat|
            f <= h < f + k ==> #[trigger] s.frames.contains_key(h) && s.frames[h] is Root
                && !s.in_run_page(h),
        !(s.frames[f + k] is Root && !s.in_run_page(f + k)),
    ensures
        large_frames_reason(s.frames, run_pages(s), f, 0) == if s.frames[f + k] is Shared
            || s.frames[f + k] is Root {
            Reason::InUse
        } else {
            Reason::Access
        },
{
    lemma_large_frames_skip(s, f, k);
    reveal_with_fuel(large_frames_reason, 1);
    assert(run_pages(s)(f + k) == s.in_run_page(f + k));
}

/// After `k` frames of a large map from frame `f` on that are the root's alone and in no VP's run
/// page, the reason for the map's frames is the one from the `k`-th frame on.
proof fn lemma_large_frames_skip(s: State, f: Frame, k: nat)
    requires
        k <= LARGE_PAGE_FRAMES,
        forall|h: nat|
            f <= h < f + k ==> #[trigger] s.frames.contains_key(h) && s.frames[h] is Root
                && !s.in_run_page(h),
    ensures
        large_frames_reason(s.frames, run_pages(s), f, 0) == large_frames_reason(
            s.frames,
            run_pages(s),
            f,
            k,
        ),
    decreases k,
{
    if k > 0 {
        let h = (f + (k - 1)) as nat;
        lemma_large_frames_skip(s, f, (k - 1) as nat);
        assert(s.frames.contains_key(h));
        assert(run_pages(s)(h) == s.in_run_page(h));
        reveal_with_fuel(large_frames_reason, 1);
    }
}

/// Child `p`'s generation is at most the last one issued (hv-spec's `inv_tlbs`), so the one that
/// `pend` gives it is newer.
pub(super) proof fn lemma_newer<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t: Partitions<A, S, E, I, V>,
    pre: State,
    p: PartitionId,
)
    requires
        t.refines_reps(pre),
        inv(pre),
        t.live(p),
    ensures
        t.generation(p) <= t.cpus.last(),
{
    assert(pre.partitions.contains_key(p));
    assert(pre.partitions[p] == t.child_view(p));
}

/// Protecting child `p`'s large mapping from guest frame `g` on with rights `perms`, which leaves
/// its translations `view`, maps the same guest frames: the large page's are mapped already.
pub(super) proof fn lemma_large_kept<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t: Partitions<A, S, E, I, V>,
    s: State,
    p: PartitionId,
    g: Gfn,
    perms: Perms,
    view: Map<Gfn, Mapping>,
)
    requires
        t.refines_reps(s),
        inv(s),
        t.live(p),
        t.child(p).space.large().contains(g),
        view == t.child(p).space.view().union_prefer_right(
            large_pages(g, t.child(p).space.view()[g].frame, perms),
        ),
    ensures
        view.dom() == t.child(p).space.view().dom(),
{
    assert(s.partitions[p] == t.child_view(p));
    assert(s.is_child(p) && s.partitions[p].large.contains(g));
    lemma_large(s.aspace(p), g);
    assert forall|x: Gfn| large_range(g).contains(x) implies #[trigger] t.child(
        p,
    ).space.view().contains_key(x) by {
        assert(in_page(g, x));
        assert(s.aspace(p).contains_key(x));
    }
    assert(view.dom() =~= t.child(p).space.view().dom());
}

/// Unmapping child `p`'s large mapping from guest frame `g` on unmaps the large page's 512 guest
/// frames, which are all mapped.
pub(super) proof fn lemma_large_unmapped_len<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(t: Partitions<A, S, E, I, V>, s: State, p: PartitionId, g: Gfn)
    requires
        t.refines_reps(s),
        inv(s),
        t.live(p),
        t.child(p).space.large().contains(g),
    ensures
        t.child(p).space.view().remove_keys(large_range(g)).len() + LARGE_PAGE_FRAMES == t.child(
            p,
        ).space.view().len(),
{
    let (view, range) = (t.child(p).space.view(), large_range(g));
    assert(s.partitions[p] == t.child_view(p));
    assert(s.is_child(p) && s.partitions[p].large.contains(g));
    lemma_large(s.aspace(p), g);
    assert forall|x: Gfn| range.contains(x) implies #[trigger] view.contains_key(x) by {
        assert(in_page(g, x));
        assert(s.aspace(p).contains_key(x));
    }
    assert(view.remove_keys(range).dom() =~= view.dom().difference(range));
    assert(view.dom().intersect(range) =~= range);
    vstd::set_lib::lemma_set_difference_len(view.dom(), range);
}

/// A map rep with the large-page flag, which maps the large page from guest frame `g` of child
/// `p` to the frames from `f` on, which were the root's alone, refines hv-spec's `map_large`:
/// the frames are shared with `p`, and `p`'s tables changed only by taking pool frames.
pub(super) proof fn lemma_mapped_large<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    mid: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    p: PartitionId,
    g: Gfn,
    f: Frame,
    perms: Perms,
)
    requires
        before.refines_reps(pre),
        before.live(p),
        forall|h: Frame|
            in_page(f, h) ==> #[trigger] pre.frames.contains_key(h) && pre.frames[h] is Root,
        mid.frames.wf(),
        mid.root == before.root,
        mid.cpus == before.cpus,
        mid.pending == before.pending,
        mid.vps == before.vps,
        mid.tsc_hz == before.tsc_hz,
        mid.apic == before.apic,
        mid.children@ == before.children@.update(p as int, mid.children@[p as int]),
        counted(mid.children@),
        mid.live(p),
        mid.child(p).phase == before.child(p).phase,
        mid.child(p).tsc_offset == before.child(p).tsc_offset,
        mid.child(p).apic_frequency == before.child(p).apic_frequency,
        mid.child(p).apic == before.child(p).apic,
        mid.child(p).flush == before.child(p).flush,
        mid.child(p).space.wf(),
        mid.child(p).space.large() == before.child(p).space.large().insert(g),
        mid.child(p).space.view() == before.child(p).space.view().union_prefer_right(
            large_pages(g, f, perms),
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
        after.vps == mid.vps,
        after.tsc_hz == mid.tsc_hz,
        after.apic == mid.apic,
        after.frames@.dom() == mid.frames@.dom(),
        forall|h: Frame|
            #![trigger after.frames@[h]]
            after.frames@.contains_key(h) ==> after.frames@[h] == if in_page(f, h) {
                FrameState::Shared { child: p }
            } else {
                mid.frames@[h]
            },
        after.caches_safe(),
    ensures
        pool_moves(
            map_large(pre, p, g, f, perms),
            State { frames: after.frames@, ..map_large(pre, p, g, f, perms) },
        ),
        after.refines_reps(State { frames: after.frames@, ..map_large(pre, p, g, f, perms) }),
{
    let mapped = map_large(pre, p, g, f, perms);
    let post = State { frames: after.frames@, ..mapped };
    lemma_retabled(before, mid, pre, p);
    assert(pre.partitions[p] == before.child_view(p));
    assert(Map::new(large_page(g), |x: Gfn| Mapping { frame: (f + (x - g)) as nat, perms })
        =~= large_pages(g, f, perms));
    assert(post.partitions[p] =~= after.child_view(p));
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(mid.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(mid.frames@, q) == mid.metadata(q));
        assert forall|h: Frame| #[trigger]
            pool_of(after.frames@, q).contains(h) == pool_of(mid.frames@, q).contains(h) by {
            if in_page(f, h) && mid.frames@.contains_key(h) {
                assert(pre.frames.contains_key(h));
            }
        }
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
    assert forall|h: Frame|
        #![trigger after.frames@[h]]
        after.frames@.contains_key(h) && after.frames@[h] is HvPool implies after.hides(h) by {
        assert(mid.frames@[h] is HvPool);
    }
    assert(post.frames.dom() =~= mapped.frames.dom());
    assert forall|h: Frame| #[trigger]
        post.frames.contains_key(h) && post.frames[h] != mapped.frames[h] implies {
        &&& mapped.frames[h] is HvPool
        &&& post.frames[h] is HvPool
        &&& mapped.frames[h]->user is Some ==> mapped.partitions.contains_key(
            mapped.frames[h]->user->0,
        )
        &&& post.frames[h]->user is Some ==> mapped.partitions.contains_key(post.frames[h]->user->0)
    } by {
        assert(mid.frames@[h] != pre.frames[h]);
    }
}

/// Once the pending invalidation and drain are done, the table refines what it refined between
/// reps.
pub(super) proof fn lemma_ended<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    s: State,
)
    requires
        before.refines_reps(s),
        after.frames == before.frames,
        after.children == before.children,
        after.vps == before.vps,
        after.tsc_hz == before.tsc_hz,
        after.apic == before.apic,
        after.cpus.last() == before.cpus.last(),
        forall|q: nat| #[trigger] after.cpus.generation(q) == before.cpus.generation(q),
        forall|q: nat| !#[trigger] after.cpus.pending(q),
        after.pending is None,
        after.root.ept == before.root.ept,
        after.root.iommu.wf(),
        after.root.iommu.reserve() == before.root.iommu.reserve(),
        after.root.iommu.view() == before.root.iommu.view(),
        after.root.iommu.hidden() == before.root.iommu.hidden(),
        after.root.iommu.stale().is_empty(),
        !after.root.drain,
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

/// An unmap rep that skips guest frame `g` of child `p`, which isn't mapped, changes only which
/// pool frames hold `p`'s tables.
pub(super) proof fn lemma_skipped<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    p: PartitionId,
    g: Gfn,
)
    requires
        before.refines_reps(pre),
        before.live(p),
        !before.child(p).space.view().contains_key(g),
        !before.child(p).space.large().contains(large_base(g)),
        after.frames.wf(),
        after.root == before.root,
        after.cpus == before.cpus,
        after.pending == before.pending,
        after.vps == before.vps,
        after.tsc_hz == before.tsc_hz,
        after.apic == before.apic,
        after.children@ == before.children@.update(p as int, after.children@[p as int]),
        counted(after.children@),
        after.live(p),
        after.child(p).phase == before.child(p).phase,
        after.child(p).tsc_offset == before.child(p).tsc_offset,
        after.child(p).apic_frequency == before.child(p).apic_frequency,
        after.child(p).apic == before.child(p).apic,
        after.child(p).flush == before.child(p).flush,
        after.child(p).space.wf(),
        after.child(p).space.large() == before.child(p).space.large(),
        after.child(p).space.view() == before.child(p).space.view().remove(g),
        retabled(
            before.frames@,
            after.frames@,
            p,
            before.child(p).space.tables(),
            after.child(p).space.tables(),
        ),
        after.caches_safe(),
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
pub(super) proof fn lemma_pool_only<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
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
        after.vps == before.vps,
        after.tsc_hz == before.tsc_hz,
        after.apic == before.apic,
        after.children@ == before.children@.update(p as int, after.children@[p as int]),
        counted(after.children@),
        after.live(p),
        after.child(p).phase == before.child(p).phase,
        after.child(p).tsc_offset == before.child(p).tsc_offset,
        after.child(p).apic_frequency == before.child(p).apic_frequency,
        after.child(p).apic == before.child(p).apic,
        after.child(p).flush == before.child(p).flush,
        after.child(p).space.wf(),
        after.child(p).space.large() == before.child(p).space.large(),
        after.child(p).space.view() == before.child(p).space.view(),
        retabled(
            before.frames@,
            after.frames@,
            p,
            before.child(p).space.tables(),
            after.child(p).space.tables(),
        ),
        after.caches_safe(),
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
pub(super) proof fn lemma_retabled<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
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
        after.vps == before.vps,
        after.children@ == before.children@.update(p as int, after.children@[p as int]),
        counted(after.children@),
        after.live(p),
        after.child(p).phase == before.child(p).phase,
        after.child(p).tsc_offset == before.child(p).tsc_offset,
        after.child(p).apic_frequency == before.child(p).apic_frequency,
        after.child(p).apic == before.child(p).apic,
        after.child(p).flush == before.child(p).flush,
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
    let records = before.vps.metadata(p);
    assert(pool_of(before.frames@, p) == from + records);
    lemma_retabled_hides(before, after, p, from, to);
    assert forall|q: PartitionId| #[trigger] after.live(q) == before.live(q) by {}
    assert forall|q: PartitionId| #[trigger] after.vps.phase(q) == after.phase(q) by {
        assert(before.vps.phase(q) == before.phase(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
        assert forall|f: Frame| #[trigger]
            pool_of(after.frames@, q).contains(f) == (if q == p {
                to.contains(f) || records.contains(f)
            } else {
                pool_of(before.frames@, q).contains(f)
            }) by {
            if from.contains(f) || records.contains(f) {
                assert(pool_of(before.frames@, p).contains(f));
            }
            if pool_of(after.frames@, q).contains(f) && !(to.contains(f) && !from.contains(f)) && !(
            from.contains(f) && !to.contains(f)) {
                assert(after.frames@[f] == before.frames@[f]);
                assert(pool_of(before.frames@, q).contains(f));
            }
        }
        if q == p {
            assert(pool_of(after.frames@, q) =~= to + records);
        } else {
            assert(pool_of(after.frames@, q) =~= pool_of(before.frames@, q));
        }
    }
    assert forall|f: Frame| to.contains(f) implies !records.contains(f) by {
        if records.contains(f) {
            assert(pool_of(before.frames@, p).contains(f));
        }
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(
        q,
    ).space.tables().disjoint(after.vps.metadata(q)) by {
        assert(before.live(q));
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
pub(super) proof fn lemma_unmapped<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    mid: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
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
        !before.child(p).space.large().contains(large_base(g)),
        mid.frames.wf(),
        mid.root == before.root,
        mid.cpus == before.cpus,
        mid.pending == before.pending,
        mid.vps == before.vps,
        mid.tsc_hz == before.tsc_hz,
        mid.apic == before.apic,
        mid.children@ == before.children@.update(p as int, mid.children@[p as int]),
        counted(mid.children@),
        mid.live(p),
        mid.child(p).phase == before.child(p).phase,
        mid.child(p).tsc_offset == before.child(p).tsc_offset,
        mid.child(p).apic_frequency == before.child(p).apic_frequency,
        mid.child(p).apic == before.child(p).apic,
        mid.child(p).flush == before.child(p).flush,
        mid.child(p).space.wf(),
        mid.child(p).space.large() == before.child(p).space.large(),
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
        after.pending == Some(p as u16),
        after.vps == mid.vps,
        after.tsc_hz == mid.tsc_hz,
        after.apic == mid.apic,
        after.cpus.last() == mid.cpus.last() + 1,
        after.cpus.generation(p) == Some(after.cpus.last()),
        forall|q: nat| q != p ==> #[trigger] after.cpus.generation(q) == mid.cpus.generation(q),
        forall|q: nat| #[trigger] after.cpus.pending(q) == (q == p),
        moved(
            mid.frames@,
            after.frames@,
            before.child(p).space.view()[g].frame,
            FrameState::Shared { child: p },
            FrameState::Root,
            unshared,
        ),
        after.caches_safe(),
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
pub(super) proof fn lemma_protected<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    mid: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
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
        !before.child(p).space.large().contains(large_base(g)),
        perms.read,
        mid.frames == before.frames,
        mid.root == before.root,
        mid.cpus == before.cpus,
        mid.pending == before.pending,
        mid.vps == before.vps,
        mid.tsc_hz == before.tsc_hz,
        mid.apic == before.apic,
        mid.children@ == before.children@.update(p as int, mid.children@[p as int]),
        counted(mid.children@),
        mid.live(p),
        mid.child(p).phase == before.child(p).phase,
        mid.child(p).tsc_offset == before.child(p).tsc_offset,
        mid.child(p).apic_frequency == before.child(p).apic_frequency,
        mid.child(p).apic == before.child(p).apic,
        mid.child(p).flush == before.child(p).flush,
        mid.child(p).space.wf(),
        mid.child(p).space.tables() == before.child(p).space.tables(),
        mid.child(p).space.large() == before.child(p).space.large(),
        mid.child(p).space.view() == before.child(p).space.view().insert(
            g,
            Mapping { perms, ..before.child(p).space.view()[g] },
        ),
        after.frames == mid.frames,
        after.children == mid.children,
        after.root == mid.root,
        after.pending == Some(p as u16),
        after.vps == mid.vps,
        after.tsc_hz == mid.tsc_hz,
        after.apic == mid.apic,
        after.cpus.last() == mid.cpus.last() + 1,
        after.cpus.generation(p) == Some(after.cpus.last()),
        forall|q: nat| q != p ==> #[trigger] after.cpus.generation(q) == mid.cpus.generation(q),
        forall|q: nat| #[trigger] after.cpus.pending(q) == (q == p),
        after.caches_safe(),
    ensures
        rep_ok(pre, Rep::ProtectGpa { partition: p, gfn: g, perms, large: false }, Output::None),
        after.refines_reps(protect(pre, p, g, perms)),
{
    let post = protect(pre, p, g, perms);
    assert(pre.partitions[p] == before.child_view(p));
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
}

/// A protect rep with the large-page flag, which gives the large mapping from guest frame `g` of
/// child `p` rights `perms`, refines hv-spec's `protect_large`: `p` has the next generation, and
/// the CPUs that run `p` flush once the pending invalidation is done.
pub(super) proof fn lemma_protected_large<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(
    before: Partitions<A, S, E, I, V>,
    mid: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    p: PartitionId,
    g: Gfn,
    perms: Perms,
)
    requires
        before.refines_reps(pre),
        inv(pre),
        before.live(p),
        before.child(p).space.large().contains(g),
        perms.read,
        mid.frames == before.frames,
        mid.root == before.root,
        mid.cpus == before.cpus,
        mid.pending == before.pending,
        mid.vps == before.vps,
        mid.tsc_hz == before.tsc_hz,
        mid.apic == before.apic,
        mid.children@ == before.children@.update(p as int, mid.children@[p as int]),
        counted(mid.children@),
        mid.live(p),
        mid.child(p).phase == before.child(p).phase,
        mid.child(p).tsc_offset == before.child(p).tsc_offset,
        mid.child(p).apic_frequency == before.child(p).apic_frequency,
        mid.child(p).apic == before.child(p).apic,
        mid.child(p).flush == before.child(p).flush,
        mid.child(p).space.wf(),
        mid.child(p).space.tables() == before.child(p).space.tables(),
        mid.child(p).space.large() == before.child(p).space.large(),
        mid.child(p).space.view() == before.child(p).space.view().union_prefer_right(
            large_pages(g, before.child(p).space.view()[g].frame, perms),
        ),
        after.frames == mid.frames,
        after.children == mid.children,
        after.root == mid.root,
        after.pending == Some(p as u16),
        after.vps == mid.vps,
        after.tsc_hz == mid.tsc_hz,
        after.apic == mid.apic,
        after.cpus.last() == mid.cpus.last() + 1,
        after.cpus.generation(p) == Some(after.cpus.last()),
        forall|q: nat| q != p ==> #[trigger] after.cpus.generation(q) == mid.cpus.generation(q),
        forall|q: nat| #[trigger] after.cpus.pending(q) == (q == p),
        after.caches_safe(),
    ensures
        rep_ok(pre, Rep::ProtectGpa { partition: p, gfn: g, perms, large: true }, Output::None),
        after.refines_reps(protect_large(pre, p, g, perms)),
{
    let post = protect_large(pre, p, g, perms);
    let a = pre.aspace(p);
    assert(pre.partitions[p] == before.child_view(p));
    lemma_large(a, g);
    assert(mid.child(p).space.view() =~= Map::new(
        a.dom(),
        |x: Gfn|
            if in_page(g, x) {
                Mapping { perms, ..a[x] }
            } else {
                a[x]
            },
    ));
    assert(post.partitions[p] =~= after.child_view(p));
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
}

/// When no guest frame of the large page from `g` is mapped in child `p`'s address space, a
/// large unmap there skips.
pub(super) proof fn lemma_maps_none<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t: Partitions<A, S, E, I, V>,
    pre: State,
    p: PartitionId,
    g: Gfn,
)
    requires
        t.refines_reps(pre),
        t.live(p),
        !(exists|x: nat|
            large_range(g).contains(x) && #[trigger] t.child(p).space.view().contains_key(x)),
    ensures
        !maps_any(pre, p, g),
{
    assert(pre.partitions[p] == t.child_view(p));
    if maps_any(pre, p, g) {
        let x = choose|x: Gfn| #[trigger] pre.aspace(p).contains_key(x) && in_page(g, x);
        assert(large_range(g).contains(x));
    }
}

/// What a large unmap in child `p` starts from: each of `p`'s translations is to a frame shared
/// with `p`, `p`'s tables are its pool frames, and the large page from `g` on fits below 2^64.
pub(super) proof fn lemma_unmap_facts<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t: Partitions<A, S, E, I, V>,
    pre: State,
    p: PartitionId,
    g: Gfn,
)
    requires
        t.refines_reps(pre),
        inv(pre),
        t.live(p),
        g % LARGE_PAGE_FRAMES == 0,
        g <= u64::MAX,
    ensures
        forall|x: nat|
            #![trigger t.child(p).space.view().contains_key(x)]
            t.child(p).space.view().contains_key(x) ==> t.frames@.contains_key(
                t.child(p).space.view()[x].frame,
            ) && t.frames@[t.child(p).space.view()[x].frame] == (FrameState::Shared { child: p }),
        t.child(p).space.tables() <= pool_of(t.frames@, p),
        g + LARGE_PAGE_FRAMES <= u64::MAX + 1,
{
    assert(pre.partitions[p] == t.child_view(p));
    assert(pool_of(t.frames@, p) == t.metadata(p));
    assert forall|x: nat|
        #![trigger t.child(p).space.view().contains_key(x)]
        t.child(p).space.view().contains_key(x) implies t.frames@.contains_key(
        t.child(p).space.view()[x].frame,
    ) && t.frames@[t.child(p).space.view()[x].frame] == (FrameState::Shared { child: p }) by {
        assert(pre.aspace(p)[x] == t.child(p).space.view()[x]);
    }
    assert(g + 512 <= 0x1_0000_0000_0000_0000) by (nonlinear_arith)
        requires
            g % 512 == 0,
            g <= 0xffff_ffff_ffff_ffff,
    ;
}

/// Unmapping the large mapping from guest frame `g` of child `p`, whose first frame is `first`,
/// leaves its 512 frames shared with `p`, below the frames' limit `limit`.
pub(super) proof fn lemma_large_frames<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    pre: State,
    p: PartitionId,
    g: Gfn,
    first: Frame,
    f1: Map<Frame, FrameState>,
    t1: Set<Frame>,
    limit: nat,
)
    requires
        before.refines_reps(pre),
        inv(pre),
        before.live(p),
        before.child(p).space.large().contains(g),
        before.child(p).space.view()[g].frame == first,
        before.frames@.dom() == Set::range(0, limit),
        t1 <= before.child(p).space.tables(),
        retabled(before.frames@, f1, p, before.child(p).space.tables(), t1),
    ensures
        first + LARGE_PAGE_FRAMES <= limit,
        forall|h: nat|
            first <= h < first + LARGE_PAGE_FRAMES ==> #[trigger] f1.contains_key(h) && f1[h] == (
            FrameState::Shared { child: p }),
{
    let a = pre.aspace(p);
    assert(pre.partitions[p] == before.child_view(p));
    assert(pool_of(before.frames@, p) == before.metadata(p));
    assert(pre.is_child(p) && pre.partitions[p].large.contains(g));
    lemma_large(a, g);
    assert forall|h: nat| first <= h < first + LARGE_PAGE_FRAMES implies #[trigger] f1.contains_key(
        h,
    ) && f1[h] == (FrameState::Shared { child: p }) by {
        let x = (g + (h - first)) as nat;
        assert(in_page(g, x) && a.contains_key(x));
        assert(a[x].frame == h);
        if before.child(p).space.tables().contains(h) {
            assert(pool_of(before.frames@, p).contains(h));
        }
    }
    let last = (g + (LARGE_PAGE_FRAMES - 1)) as nat;
    assert(in_page(g, last) && a.contains_key(last));
    assert(a[last].frame == first + (LARGE_PAGE_FRAMES - 1));
    assert(before.frames@.contains_key(a[last].frame));
}

/// The 512 frames from `first` on, of the large mapping from guest frame `g` of child `p`, are
/// exactly the frames that hv-spec's large unmap there frees.
pub(super) proof fn lemma_large_freed<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    pre: State,
    p: PartitionId,
    g: Gfn,
    first: Frame,
    freed: Set<Frame>,
)
    requires
        before.refines_reps(pre),
        inv(pre),
        before.live(p),
        before.child(p).space.large().contains(g),
        before.child(p).space.view()[g].frame == first,
        freed == Set::range(first, first + LARGE_PAGE_FRAMES),
    ensures
        forall|h: Frame| #[trigger] freed.contains(h) <==> frees(pre, p, g, h),
{
    let a = pre.aspace(p);
    assert(pre.partitions[p] == before.child_view(p));
    assert(pre.is_child(p) && pre.partitions[p].large.contains(g));
    lemma_large(a, g);
    assert forall|h: Frame| #[trigger] freed.contains(h) <==> frees(pre, p, g, h) by {
        if freed.contains(h) {
            let x = (g + (h - first)) as nat;
            assert(in_page(g, x) && a.contains_key(x) && a[x].frame == h);
        }
        if frees(pre, p, g, h) {
            let x = choose|x: Gfn| #[trigger] a.contains_key(x) && in_page(g, x) && a[x].frame == h;
            assert(a[x].frame == first + (x - g));
        }
    }
}

/// A large unmap rep that clears the large page from guest frame `g` of child `p`, which maps
/// something, refines hv-spec's `unmap_large`: the frames in `freed` are the root's alone again,
/// `p` has the next generation, and `p`'s tables changed only by returning to the pool.
pub(super) proof fn lemma_unmapped_large<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(
    before: Partitions<A, S, E, I, V>,
    mid: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    p: PartitionId,
    g: Gfn,
    freed: Set<Frame>,
)
    requires
        before.refines_reps(pre),
        inv(pre),
        before.live(p),
        g % LARGE_PAGE_FRAMES == 0,
        maps_any(pre, p, g),
        forall|h: Frame| #[trigger] freed.contains(h) <==> frees(pre, p, g, h),
        mid.frames.wf(),
        mid.root == before.root,
        mid.cpus == before.cpus,
        mid.pending == before.pending,
        mid.vps == before.vps,
        mid.tsc_hz == before.tsc_hz,
        mid.apic == before.apic,
        mid.children@ == before.children@.update(p as int, mid.children@[p as int]),
        counted(mid.children@),
        mid.live(p),
        mid.child(p).phase == before.child(p).phase,
        mid.child(p).tsc_offset == before.child(p).tsc_offset,
        mid.child(p).apic_frequency == before.child(p).apic_frequency,
        mid.child(p).apic == before.child(p).apic,
        mid.child(p).flush == before.child(p).flush,
        mid.child(p).space.wf(),
        mid.child(p).space.large() == before.child(p).space.large().remove(g),
        mid.child(p).space.view() == before.child(p).space.view().remove_keys(large_range(g)),
        mid.child(p).space.tables() <= before.child(p).space.tables(),
        mid.frames@.dom() == before.frames@.dom(),
        forall|h: Frame|
            #![trigger mid.frames@[h]]
            mid.frames@.contains_key(h) ==> mid.frames@[h] == if freed.contains(h) {
                FrameState::Root
            } else if before.child(p).space.tables().contains(h) && !mid.child(
                p,
            ).space.tables().contains(h) {
                FrameState::HvPool { user: None }
            } else {
                before.frames@[h]
            },
        after.frames == mid.frames,
        after.children == mid.children,
        after.root == mid.root,
        after.pending == Some(p as u16),
        after.vps == mid.vps,
        after.tsc_hz == mid.tsc_hz,
        after.apic == mid.apic,
        after.cpus.last() == mid.cpus.last() + 1,
        after.cpus.generation(p) == Some(after.cpus.last()),
        forall|q: nat| q != p ==> #[trigger] after.cpus.generation(q) == mid.cpus.generation(q),
        forall|q: nat| #[trigger] after.cpus.pending(q) == (q == p),
        after.caches_safe(),
    ensures
        rep_ok(pre, Rep::UnmapGpa { partition: p, gfn: g, large: true }, Output::None),
        pool_moves(
            unmap_large(pre, p, g),
            State { frames: after.frames@, ..unmap_large(pre, p, g) },
        ),
        after.refines_reps(State { frames: after.frames@, ..unmap_large(pre, p, g) }),
{
    let t0 = before.child(p).space.tables();
    let t1 = mid.child(p).space.tables();
    let records = before.vps.metadata(p);
    let cleared = unmap_large(pre, p, g);
    let post = State { frames: after.frames@, ..cleared };
    assert(pre.partitions[p] == before.child_view(p));
    assert(pool_of(before.frames@, p) == t0 + records);
    assert(large_range(g) =~= large_page(g));
    assert(post.partitions[p] =~= after.child_view(p));
    // A freed frame was shared with `p`, so it held no metadata.
    assert forall|h: Frame| #[trigger] freed.contains(h) implies before.frames@.contains_key(h)
        && before.frames@[h] == (FrameState::Shared { child: p }) by {
        let x = choose|x: Gfn| #[trigger]
            pre.aspace(p).contains_key(x) && in_page(g, x) && pre.aspace(p)[x].frame == h;
        assert(pre.aspace(p)[x].frame == h);
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(mid.live(q));
        if q != p {
            assert(mid.children@[q as int] == before.children@[q as int]);
            assert(before.live(q));
        }
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
        assert forall|h: Frame| #[trigger]
            pool_of(after.frames@, q).contains(h) == (if q == p {
                t1.contains(h) || records.contains(h)
            } else {
                pool_of(before.frames@, q).contains(h)
            }) by {
            if t0.contains(h) || records.contains(h) {
                assert(pool_of(before.frames@, p).contains(h));
            }
            if after.frames@.contains_key(h) {
                assert(mid.frames@.contains_key(h));
            }
            if pool_of(after.frames@, q).contains(h) && !freed.contains(h) && !(t0.contains(h)
                && !t1.contains(h)) {
                assert(mid.frames@[h] == before.frames@[h]);
                assert(pool_of(before.frames@, q).contains(h));
            }
        }
        if q == p {
            assert(pool_of(after.frames@, q) =~= t1 + records);
        } else {
            assert(pool_of(after.frames@, q) =~= pool_of(before.frames@, q));
        }
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(
        q,
    ).space.tables().disjoint(after.vps.metadata(q)) by {
        assert(before.live(q));
    }
    assert forall|h: Frame|
        #![trigger after.frames@[h]]
        after.frames@.contains_key(h) && after.frames@[h] is HvPool implies after.hides(h) by {
        assert(mid.frames@.contains_key(h));
        if t0.contains(h) {
            assert(pool_of(before.frames@, p).contains(h));
        }
        assert(before.frames@[h] is HvPool);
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
    assert(post.frames.dom() =~= cleared.frames.dom());
    assert forall|h: Frame| #[trigger]
        post.frames.contains_key(h) && post.frames[h] != cleared.frames[h] implies {
        &&& cleared.frames[h] is HvPool
        &&& post.frames[h] is HvPool
        &&& cleared.frames[h]->user is Some ==> cleared.partitions.contains_key(
            cleared.frames[h]->user->0,
        )
        &&& post.frames[h]->user is Some ==> cleared.partitions.contains_key(
            post.frames[h]->user->0,
        )
    } by {
        assert(mid.frames@.contains_key(h));
        if t0.contains(h) {
            assert(pool_of(before.frames@, p).contains(h));
        }
    }
}

} // verus!
