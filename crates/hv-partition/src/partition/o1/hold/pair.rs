// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What one CPU caches of a partition that a hold of the partition table's lock keeps, at the
//! hold's end (T4's O1, option (B') of 2026-12-04): for each of its live pairs of the partition,
//! what the CPU's cache model allows at the partition's last memory, with the tables that the hold
//! dropped dead (`lemma_hold_pair`).
//!
//! The proof starts from the CPU's last step that left nothing of the partition in its cache
//! (`last_clean`). After that step, the CPU never flushed the partition and never purged, so its
//! pair stayed. The generation that the pair stands for began by then (`lemma_hold_starts`), and
//! hv-paging's `cache::trace::lemma_trace` takes the cache from there. If there's no such step, the CPU held the
//! pair at the hold's start, and the pair was live then (`lemma_hold_running`), so `cpu_ok` gives
//! what the CPU cached at the start, and `lemma_trace` takes it from there.

use hv_hwspec::addr::PhysMem;
use hv_paging::cache::trace::{
    dead_at, lemma_trace, lemma_trace_split, trace, trace_at, trace_step,
};
use hv_paging::cache::{CacheModel, lemma_dead_ok_subset};
use hv_paging::format::Format;
use hv_paging::table::spec::{agrees, disciplined, dropped};
use hv_shootdown::protocol::Phase;
use hv_spec::prim::*;
use vstd::prelude::*;

use super::super::cpu::{live_pair, paired, tags_paired, tlb_clean};
use super::{CpuStep, CpuTrace, Timeline, flushes, lemma_hold_tags, running, runs_paired};

verus! {

impl Timeline {
    /// The memory of partition `p`'s EPT current after the first `j` steps of a trace.
    pub open spec fn after(self, p: PartitionId, j: int) -> int {
        trace_at(self.at_of(p), (self.n)(p), j)
    }
}

/// The last of a trace's first `j + 1` caches, `tlbs(0)` to `tlbs(j)`, that holds nothing under the
/// root that `eptp` names, or -1 if each of them holds something.
pub open spec fn last_clean<C: CacheModel>(tlbs: spec_fn(int) -> C::State, eptp: u64, j: nat) -> int
    decreases j,
{
    if tlb_clean::<C>(tlbs(j as int), eptp) {
        j as int
    } else if j == 0 {
        -1
    } else {
        last_clean::<C>(tlbs, eptp, (j - 1) as nat)
    }
}

proof fn lemma_last_clean<C: CacheModel>(tlbs: spec_fn(int) -> C::State, eptp: u64, j: nat)
    ensures
        -1 <= last_clean::<C>(tlbs, eptp, j) <= j,
        last_clean::<C>(tlbs, eptp, j) >= 0 ==> tlb_clean::<C>(
            tlbs(last_clean::<C>(tlbs, eptp, j)),
            eptp,
        ),
        forall|i: int|
            last_clean::<C>(tlbs, eptp, j) < i <= j ==> !tlb_clean::<C>(#[trigger] tlbs(i), eptp),
    decreases j,
{
    if !tlb_clean::<C>(tlbs(j as int), eptp) && j > 0 {
        lemma_last_clean::<C>(tlbs, eptp, (j - 1) as nat);
    }
}

/// Through steps from `a` to `j` that don't flush partition `p`, the generation that the CPU last
/// flushed `p` at stays.
proof fn lemma_hold_flushed<C: CacheModel>(
    tr: CpuTrace<C>,
    caps: C::Caps,
    eptp: spec_fn(PartitionId) -> u64,
    p: PartitionId,
    a: int,
    j: int,
)
    requires
        tr.ok(caps, eptp),
        0 <= a <= j <= tr.len,
        forall|i: int| a <= i < tr.len ==> !flushes(#[trigger] (tr.steps)(i), p),
    ensures
        (tr.ls)(j).flushed_gen(p) == (tr.ls)(a).flushed_gen(p),
    decreases j - a,
{
    if j > a {
        lemma_hold_flushed(tr, caps, eptp, p, a, j - 1);
        let i = j - 1;
        assert(tr.step(caps, eptp, i));
        assert(!flushes((tr.steps)(i), p));
        assert((tr.ls)(i + 1) == (tr.ls)(j));
    }
}

/// The generation that the CPU last flushed kept partition `p` at, and the one that it read if
/// it's checked `p`, began at or before the memory current after the first `j` steps of its trace.
proof fn lemma_hold_starts<C: CacheModel>(
    tr: CpuTrace<C>,
    caps: C::Caps,
    eptp: spec_fn(PartitionId) -> u64,
    tl: Timeline,
    p: PartitionId,
    j: int,
)
    requires
        tr.ok(caps, eptp),
        tl.ok(tr),
        (tl.kept)(p),
        (tl.start)(p, (tr.ls)(0).flushed_gen(p)) <= (tl.n)(p),
        forall|g: nat|
            (tr.ls)(0).phase == (Phase::Checked { p, g }) ==> #[trigger] (tl.start)(p, g) <= (tl.n)(
                p,
            ),
        0 <= j <= tr.len,
    ensures
        (tl.start)(p, (tr.ls)(j).flushed_gen(p)) <= tl.after(p, j),
        forall|g: nat|
            (tr.ls)(j).phase == (Phase::Checked { p, g }) ==> #[trigger] (tl.start)(p, g)
                <= tl.after(p, j),
    decreases j,
{
    if j > 0 {
        lemma_hold_starts(tr, caps, eptp, tl, p, j - 1);
        let i = j - 1;
        assert(tl.after(p, j) == (tl.at)(p, i));
        assert(tl.after(p, i) <= (tl.at)(p, i)) by {
            if i > 0 {
                assert((tl.at)(p, i - 1) <= (tl.at)(p, i));
            } else {
                assert((tl.n)(p) <= (tl.at)(p, 0));
            }
        }
        assert(tr.step(caps, eptp, i));
        assert((tr.ls)(i + 1) == (tr.ls)(j));
        // A check of p reads a generation that began by then (the timeline).
        assert(match (tr.steps)(i) {
            CpuStep::Check { q, g } => (tl.kept)(q) ==> tl.gens0[q] <= g && (tl.start)(q, g) <= (
            tl.at)(q, i),
            _ => true,
        });
    }
}

/// Through steps that don't flush partition `p`, a CPU that runs `p`, or has read a generation of
/// `p` that `g` isn't behind, with `g` the generation that it flushed `p` at before the hold, did
/// so at the hold's start, or `g` is p's generation at the start: any generation that it reads
/// during the hold is at least that one.
proof fn lemma_hold_running<C: CacheModel>(
    tr: CpuTrace<C>,
    caps: C::Caps,
    eptp: spec_fn(PartitionId) -> u64,
    tl: Timeline,
    p: PartitionId,
    g: nat,
    j: int,
)
    requires
        tr.ok(caps, eptp),
        tl.ok(tr),
        (tl.kept)(p),
        g <= tl.gens0[p],
        (tr.ls)(0).flushed_gen(p) == g,
        forall|i: int| 0 <= i < tr.len ==> !flushes(#[trigger] (tr.steps)(i), p),
        0 <= j <= tr.len,
    ensures
        (tr.ls)(j).flushed_gen(p) == g,
        running((tr.ls)(j), p, g) ==> running((tr.ls)(0), p, g) || g == tl.gens0[p],
    decreases j,
{
    if j > 0 {
        lemma_hold_running(tr, caps, eptp, tl, p, g, j - 1);
        let i = j - 1;
        assert(tr.step(caps, eptp, i));
        assert(!flushes((tr.steps)(i), p));
        assert((tr.ls)(i + 1) == (tr.ls)(j));
        assert(match (tr.steps)(i) {
            CpuStep::Check { q, g } => (tl.kept)(q) ==> tl.gens0[q] <= g && (tl.start)(q, g) <= (
            tl.at)(q, i),
            _ => true,
        });
    }
}

/// A CPU's trace through a hold is a trace of its caches over kept partition `p`'s tables
/// (hv-paging's `cache::trace::trace`): its protocol steps and flushes only evict, and a fill that
/// adds a mapping is one of the CPU's fills, while it runs `p` or a partition whose root differs
/// from p's. Its cache's tags stay paired (`lemma_hold_tags`), as each flush needs.
proof fn lemma_hold_trace<C: CacheModel>(
    tr: CpuTrace<C>,
    caps: C::Caps,
    eptp: spec_fn(PartitionId) -> u64,
    tl: Timeline,
    p: PartitionId,
)
    requires
        tr.ok(caps, eptp),
        tl.ok(tr),
        (tl.kept)(p),
        (tl.n)(p) <= (tl.n2)(p),
        tags_paired::<C>((tr.ls)(0), (tr.tlbs)(0), eptp),
        runs_paired((tr.ls)(0)),
        forall|j: int|
            0 <= j < tr.len && #[trigger] (tr.steps)(j) is Fill ==> match (tr.ls)(j).phase {
                Phase::Inside { p: q } => q == p || C::root(eptp(q)) != C::root(eptp(p)),
                _ => true,
            },
    ensures
        trace::<C>(tr.tlbs, tl.at_of(p), tr.len, (tl.n)(p), (tl.n2)(p), tr.pm, caps, tr.ctx),
        forall|j: int|
            #![trigger (tr.ctx)(j)]
            0 <= j < tr.len && C::fill(
                (tr.pm)(j),
                caps,
                (tr.ctx)(j),
                (tr.tlbs)(j),
                (tr.tlbs)(j + 1),
            ) && !C::evicts((tr.tlbs)(j), (tr.tlbs)(j + 1)) ==> C::ptr((tr.ctx)(j)) == eptp(p)
                || C::root(C::ptr((tr.ctx)(j))) != C::root(eptp(p)),
{
    let atp = tl.at_of(p);
    assert forall|j: int| 0 <= j < tr.len implies (tl.n)(p) <= #[trigger] atp(j) <= (tl.n2)(p) by {
        assert((tl.n)(p) <= (tl.at)(p, j) <= (tl.n2)(p));
    }
    assert forall|i: int, j: int| #![trigger atp(i), atp(j)] 0 <= i <= j < tr.len implies atp(i)
        <= atp(j) by {
        assert((tl.at)(p, i) <= (tl.at)(p, j));
    }
    // Every step but a fill evicts: a flush only removes, and the others leave the cache as it was.
    assert forall|j: int| 0 <= j < tr.len && !((tr.steps)(j) is Fill) implies C::evicts(
        #[trigger] (tr.tlbs)(j),
        (tr.tlbs)(j + 1),
    ) by {
        assert(tr.step(caps, eptp, j));
        match (tr.steps)(j) {
            CpuStep::Evict => {},
            CpuStep::Flush { q, g } => {
                lemma_hold_tags::<C>(tr, caps, eptp, j);
                C::lemma_flush(
                    (tr.tlbs)(j),
                    (tr.tlbs)(j + 1),
                    eptp(q),
                    |r: u64| paired::<C>((tr.ls)(j), eptp, r),
                );
            },
            _ => {
                C::lemma_evicts_refl((tr.tlbs)(j));
            },
        }
    }
    assert forall|j: int| 0 <= j < tr.len implies #[trigger] trace_step::<C>(
        tr.tlbs,
        atp,
        tr.pm,
        caps,
        tr.ctx,
        j,
    ) by {
        assert(tr.step(caps, eptp, j));
    }
    assert forall|j: int|
        #![trigger (tr.ctx)(j)]
        0 <= j < tr.len && C::fill((tr.pm)(j), caps, (tr.ctx)(j), (tr.tlbs)(j), (tr.tlbs)(j + 1))
            && !C::evicts((tr.tlbs)(j), (tr.tlbs)(j + 1)) implies C::ptr((tr.ctx)(j)) == eptp(p)
        || C::root(C::ptr((tr.ctx)(j))) != C::root(eptp(p)) by {
        assert(tr.step(caps, eptp, j));
    }
}

/// The tables that read as not present while memory `k` is current, counted from memory `m` on
/// with `d1` and `e1`, are among those counted from memory `n` on with `d0` and `e0`, when `d1` is
/// within `d0` and `e0` takes every table that hv's changes dropped from `n` up to `k`.
proof fn lemma_dead_at_within<F: Format>(
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    m: int,
    k: int,
    root: u64,
    d1: Set<u64>,
    e1: Set<u64>,
    d0: Set<u64>,
    e0: Set<u64>,
)
    requires
        n <= m <= k,
        d1 <= d0,
        forall|i: int, t: u64|
            n <= i < k && #[trigger] dropped::<F>(h, i, root, 4, t) ==> e0.contains(t),
    ensures
        dead_at::<F>(h, m, k, root, d1, e1) <= dead_at::<F>(h, n, k, root, d0, e0),
{
    assert forall|t: u64| #[trigger]
        dead_at::<F>(h, m, k, root, d1, e1).contains(t) implies dead_at::<F>(
        h,
        n,
        k,
        root,
        d0,
        e0,
    ).contains(t) by {
        if !d1.contains(t) {
            let i = choose|i: int| m <= i < k && #[trigger] dropped::<F>(h, i, root, 4, t);
            assert(dropped::<F>(h, i, root, 4, t));
        }
    }
}

/// What a CPU caches of partition `p`, which a hold keeps, at the hold's end, for a live pair
/// `(p, g)` of its own then, is what its cache model allows at the hold's last memory of p's EPT,
/// `h`, with the tables of `dead_end` dead: those that hv's changes dropped since generation `g`
/// began, and those that were dead at the hold's start (`dead0`). `dead2` takes every table that
/// the hold dropped.
///
/// What it takes of the hold's start, besides the trace and the timeline:
/// - hv-shootdown's `Local::ok`: the CPU's pairs of `p` are at the generation that it flushed `p`
///   at, which is at most p's generation then, as is the generation that it read if it's checked
///   `p`;
/// - `cpu_ok`: what the CPU caches is what the model allows for its live pairs, it caches nothing
///   under p's root if it holds no pair of `p`, and its cache's tags are paired, as its flushes
///   need;
/// - the table: each generation of `p` up to its last began at a memory from which hv's changes
///   are disciplined, and those up to the hold's start began by its first memory, `n(p)`.
///
/// H1: each step's physical memory holds the memory of p's EPT current then, and reads the tables
/// that the hold dropped by then as not present. `pms(k)` is physical memory at some time while
/// memory `k` is current.
pub proof fn lemma_hold_pair<C: CacheModel>(
    tr: CpuTrace<C>,
    caps: C::Caps,
    eptp: spec_fn(PartitionId) -> u64,
    tl: Timeline,
    p: PartitionId,
    g: nat,
    gens2: Map<nat, nat>,
    h: Seq<Map<u64, Seq<u64>>>,
    dead0: Set<u64>,
    dead2: Set<u64>,
    dead_end: Set<u64>,
    max_leaf: nat,
    max_phys: u64,
    pms: spec_fn(int) -> PhysMem,
)
    requires
        tr.ok(caps, eptp),
        tl.ok(tr),
        (tl.kept)(p),
        tags_paired::<C>((tr.ls)(0), (tr.tlbs)(0), eptp),
        runs_paired((tr.ls)(0)),
        (tr.ls)(tr.len).tlb.contains((p, g)),
        live_pair((tr.ls)(tr.len), gens2, p, g),
        g == (tr.ls)(tr.len).flushed_gen(p),
        g <= gens2[p],
        forall|t: nat| #[trigger]
            (tr.ls)(0).tlb.contains((p, t)) ==> t == (tr.ls)(0).flushed_gen(p),
        (tr.ls)(0).flushed_gen(p) <= tl.gens0[p],
        forall|g0: nat| (tr.ls)(0).phase == (Phase::Checked { p, g: g0 }) ==> g0 <= tl.gens0[p],
        tl.gens0[p] <= gens2[p],
        forall|t: nat| #[trigger]
            (tr.ls)(0).tlb.contains((p, t)) && live_pair((tr.ls)(0), tl.gens0, p, t) ==> C::ok(
                (tr.tlbs)(0),
                h,
                (tl.n)(p),
                (tl.start)(p, t),
                dead0,
                caps,
                eptp(p),
            ),
        (tr.ls)(0).clean(p) ==> tlb_clean::<C>((tr.tlbs)(0), eptp(p)),
        C::ptr_ok(eptp(p), caps, max_leaf, max_phys),
        0 <= (tl.n)(p) <= (tl.n2)(p) < h.len(),
        forall|t: nat|
            t <= gens2[p] ==> 0 <= #[trigger] (tl.start)(p, t) <= (tl.n2)(p) && disciplined::<C::F>(
                h,
                (tl.start)(p, t),
                C::root(eptp(p)),
                4,
                max_leaf,
                max_phys,
            ),
        forall|t: nat| t <= tl.gens0[p] ==> #[trigger] (tl.start)(p, t) <= (tl.n)(p),
        forall|j: int|
            0 <= j < tr.len ==> agrees(#[trigger] (tr.pm)(j), h[(tl.at)(p, j)]) && C::dead_ok(
                (tr.pm)(j),
                dead_at::<C::F>(h, (tl.n)(p), (tl.at)(p, j), C::root(eptp(p)), dead0, dead2),
            ),
        forall|k: int| (tl.n)(p) < k <= (tl.n2)(p) ==> agrees(#[trigger] pms(k), h[k]),
        dead0 <= dead2,
        forall|k: int, t: u64|
            (tl.n)(p) <= k < (tl.n2)(p) && #[trigger] dropped::<C::F>(h, k, C::root(eptp(p)), 4, t)
                ==> dead2.contains(t),
        dead0 <= dead_end,
        forall|k: int, t: u64|
            (tl.start)(p, g) <= k < (tl.n2)(p) && #[trigger] dropped::<C::F>(
                h,
                k,
                C::root(eptp(p)),
                4,
                t,
            ) ==> dead_end.contains(t),
        forall|j: int|
            0 <= j < tr.len && #[trigger] (tr.steps)(j) is Fill ==> match (tr.ls)(j).phase {
                Phase::Inside { p: q } => q == p || C::root(eptp(q)) != C::root(eptp(p)),
                _ => true,
            },
    ensures
        C::ok((tr.tlbs)(tr.len), h, (tl.n2)(p), (tl.start)(p, g), dead_end, caps, eptp(p)),
{
    let e = eptp(p);
    let root = C::root(e);
    let (tlbs, len, n, n2) = (tr.tlbs, tr.len, (tl.n)(p), (tl.n2)(p));
    let atp = tl.at_of(p);
    let fi = (tl.start)(p, g);
    lemma_hold_trace(tr, caps, eptp, tl, p);
    lemma_last_clean::<C>(tlbs, e, len as nat);
    let f = last_clean::<C>(tlbs, e, len as nat);
    // The CPU doesn't flush p after its last cache that holds nothing of p: a flush of p leaves
    // nothing under p's root.
    assert forall|i: int| 0 <= i && f <= i < len implies !flushes(#[trigger] (tr.steps)(i), p) by {
        if flushes((tr.steps)(i), p) {
            assert(tr.step(caps, eptp, i));
            if let CpuStep::Flush { q, g } = (tr.steps)(i) {
                lemma_hold_tags::<C>(tr, caps, eptp, i);
                C::lemma_flush(
                    tlbs(i),
                    tlbs(i + 1),
                    eptp(q),
                    |r: u64| paired::<C>((tr.ls)(i), eptp, r),
                );
            }
            assert(tlb_clean::<C>(tlbs(i + 1), e));
        }
    }
    if f >= 0 {
        lemma_hold_flushed(tr, caps, eptp, p, f, len);
        lemma_hold_starts(tr, caps, eptp, tl, p, f);
        let m = tl.after(p, f);
        lemma_trace_split::<C>(tlbs, atp, len, n, n2, tr.pm, caps, tr.ctx, f);
        let tlbs2 = |j: int| tlbs(j + f);
        let at2 = |j: int| atp(j + f);
        let pm2 = |j: int| (tr.pm)(j + f);
        let cx2 = |j: int| (tr.ctx)(j + f);
        let none = Set::<u64>::empty();
        C::lemma_ok_clean(tlbs(f), h, m, fi, none, caps, e);
        // From step f on, each step's physical memory reads the tables dropped from memory m on
        // as not present, as it does those dropped from the hold's start on.
        assert forall|j: int| 0 <= j < len - f implies agrees(#[trigger] pm2(j), h[at2(j)])
            && C::dead_ok(pm2(j), dead_at::<C::F>(h, m, at2(j), root, none, dead_end)) by {
            assert(agrees((tr.pm)(j + f), h[(tl.at)(p, j + f)]));
            if f > 0 {
                assert((tl.at)(p, f - 1) <= (tl.at)(p, j + f));
            }
            lemma_dead_at_within::<C::F>(
                h,
                n,
                m,
                (tl.at)(p, j + f),
                root,
                none,
                dead_end,
                dead0,
                dead2,
            );
            lemma_dead_ok_subset::<C>(
                (tr.pm)(j + f),
                dead_at::<C::F>(h, n, (tl.at)(p, j + f), root, dead0, dead2),
                dead_at::<C::F>(h, m, (tl.at)(p, j + f), root, none, dead_end),
            );
        }
        assert forall|j: int|
            #![trigger cx2(j)]
            0 <= j < len - f && C::fill(pm2(j), caps, cx2(j), tlbs2(j), tlbs2(j + 1)) && !C::evicts(
                tlbs2(j),
                tlbs2(j + 1),
            ) implies C::ptr(cx2(j)) == e || C::root(C::ptr(cx2(j))) != root by {
            assert(cx2(j) == (tr.ctx)(j + f) && tlbs2(j + 1) == tlbs(j + f + 1));
        }
        lemma_trace::<C>(
            tlbs2,
            at2,
            len - f,
            h,
            fi,
            m,
            n2,
            fi,
            none,
            dead_end,
            caps,
            e,
            max_leaf,
            max_phys,
            pm2,
            pms,
            cx2,
        );
        assert(tlbs2(len - f) == tlbs(len));
    } else {
        // The CPU never flushed p, and held the pair of p that it flushed p at before the hold,
        // since it cached something of p at the start.
        lemma_hold_flushed(tr, caps, eptp, p, 0, len);
        assert(!tlb_clean::<C>(tlbs(0), e));
        assert(!(tr.ls)(0).clean(p));
        let t0 = choose|t: nat| #[trigger] (tr.ls)(0).tlb.contains((p, t));
        assert((tr.ls)(0).tlb.contains((p, t0)));
        lemma_hold_running(tr, caps, eptp, tl, p, g, len);
        assert(live_pair((tr.ls)(0), tl.gens0, p, g));
        assert forall|j: int| 0 <= j < len implies agrees(#[trigger] (tr.pm)(j), h[atp(j)])
            && C::dead_ok((tr.pm)(j), dead_at::<C::F>(h, n, atp(j), root, dead0, dead_end)) by {
            assert(agrees((tr.pm)(j), h[(tl.at)(p, j)]));
            lemma_dead_at_within::<C::F>(
                h,
                n,
                n,
                (tl.at)(p, j),
                root,
                dead0,
                dead_end,
                dead0,
                dead2,
            );
            lemma_dead_ok_subset::<C>(
                (tr.pm)(j),
                dead_at::<C::F>(h, n, (tl.at)(p, j), root, dead0, dead2),
                dead_at::<C::F>(h, n, (tl.at)(p, j), root, dead0, dead_end),
            );
        }
        lemma_trace::<C>(
            tlbs,
            atp,
            len,
            h,
            fi,
            n,
            n2,
            fi,
            dead0,
            dead_end,
            caps,
            e,
            max_leaf,
            max_phys,
            tr.pm,
            pms,
            tr.ctx,
        );
    }
}

} // verus!
