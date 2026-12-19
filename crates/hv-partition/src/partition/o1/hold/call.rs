// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! One CPU at the end of a hold of the partition table's lock that changes EPTs (T4's O1, option
//! (B') of 2026-12-04): what it caches is what hv-paging's model allows for the table that the
//! hold left (`lemma_hold_cpu`).
//! - Its cache's tags stay paired through the hold (`lemma_hold_tags`). Between calls, a CPU's
//!   pairs are of partitions with EPTs (`lemma_pair_live`), whose roots differ, so it caches
//!   nothing under the root of a partition that it holds no pair of.
//! - Between calls no unmap is in progress, so each live pair is current (`lemma_live_current`):
//!   it stands for its partition's current generation, which began after every drop (`settled`).
//!   For a partition that the hold keeps, `lemma_hold_pair` then gives what the CPU caches with no
//!   table dead, since the quarantine is empty between calls (`lemma_quiet_dead`).

use hv_hwspec::addr::PhysMem;
use hv_paging::cache::trace::dead_at;
use hv_paging::table::spec::{agrees, disciplined, dropped};
use hv_shootdown::protocol::{Phase, ShootdownProtocol};
use hv_shootdown::refinement::protocol_ok;
use hv_spec::prim::*;
use hv_spec::state::State;
use vstd::prelude::*;

use super::super::call::kept;
use super::super::cpu::{lemma_unpaired, live_pair, paired, tags_paired, tlb_clean};
use super::super::*;
use super::pair::lemma_hold_pair;
use super::{CpuTrace, Timeline, lemma_hold_tags, runs_paired};

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt<F = A::F>, I: Iommu, V: Vps> Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    /// Between calls the quarantine is empty: no invalidation is pending, and a quarantined frame
    /// waits for the pending one.
    pub(in crate::partition) proof fn lemma_quiet_dead(&self, st: State, p: PartitionId, t: u64)
        requires
            self.refines(st),
        ensures
            !self.dead()(p).contains(t),
    {
        if self.dead()(p).contains(t) {
            assert(self.quarantine@.contains_key((t / 4096) as nat));
        }
    }

    /// Between calls, a CPU's pair `(q, g)` is of a partition with an EPT, at the generation that
    /// the CPU flushed `q` at, which is at most q's: a free identifier is clean on every CPU, and
    /// no identifier is retiring.
    pub(in crate::partition) proof fn lemma_pair_live(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        c: nat,
        q: nat,
        g: nat,
    )
        requires
            self.refines(st),
            protocol_ok(s),
            self.agrees(s),
            s.local.contains_key(c),
            s.local[c].tlb.contains((q, g)),
        ensures
            self.ept_partition(q),
            g == s.local[c].flushed_gen(q),
            g <= s.gens[q],
            self.generation(q) == s.gens[q],
    {
        self.cpus.lemma_view();
        let l = s.local[c];
        assert(l.ok(s.gens, s.last));
        assert(s.ops.contains_key(q));
        if s.ops[q] is Free {
            assert(l.clean(q));
        }
        assert(self.cpus.generation(q) is Some);
    }

    /// Between calls, a CPU's live pair `(q, g)` is current: no unmap is in progress, so the
    /// CPU is fresh for q's generation.
    pub(in crate::partition) proof fn lemma_live_current(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        c: nat,
        q: nat,
        g: nat,
    )
        requires
            self.refines(st),
            protocol_ok(s),
            self.agrees(s),
            s.local.contains_key(c),
            s.local[c].tlb.contains((q, g)),
            live_pair(s.local[c], s.gens, q, g),
        ensures
            g == s.gens[q],
    {
        self.lemma_pair_live(st, s, c, q, g);
        self.cpus.lemma_view();
        assert(!self.cpus.pending(q));
        assert(!(s.ops[q] is Unmap));
        assert(s.local[c].fresh(q, s.gens[q]));
    }

    /// Timeline `tl` is that of a hold from table `self` to table `t2`, with `s` the protocol's
    /// state at the hold's start: it keeps the partitions of `self` that are still in `t2`, whose
    /// EPTs' memories run from self's last one to t2's, from their generations in `s`, which began
    /// where `t2` says.
    pub open(in crate::partition) spec fn hold_timeline(
        &self,
        t2: Self,
        s: ShootdownProtocol::State,
        tl: Timeline,
    ) -> bool {
        &&& forall|p: PartitionId| #[trigger] (tl.kept)(p) == t2.same_partition(*self, p)
        &&& forall|p: PartitionId| #[trigger] (tl.n)(p) == self.ept_history(p).len() - 1
        &&& forall|p: PartitionId| #[trigger] (tl.n2)(p) == t2.ept_history(p).len() - 1
        &&& tl.gens0 == s.gens
        &&& forall|p: PartitionId, g: nat| #[trigger] (tl.start)(p, g) == t2.start(p, g)
    }

    /// What `lemma_hold_cpu` takes of a CPU's trace `tr` through a hold from table `self` to table
    /// `t2`, besides the trace and the timeline, for each partition that the hold keeps:
    /// - H1: each step's physical memory holds the memory of p's EPT current then, and reads the
    ///   tables that the hold dropped by then as not present. `dead2(p)` takes every table that
    ///   the hold dropped, and `pms(p, k)` is physical memory at some time while memory `k` is
    ///   current;
    /// - the CPU runs, at each fill, a partition of `self` or `t2`.
    pub open(in crate::partition) spec fn hold_ok<C: CacheModel>(
        &self,
        t2: Self,
        tr: CpuTrace<C>,
        tl: Timeline,
        eptp2: spec_fn(PartitionId) -> u64,
        dead2: spec_fn(PartitionId) -> Set<u64>,
        pms: spec_fn(PartitionId, int) -> PhysMem,
    ) -> bool {
        &&& forall|p: PartitionId, j: int|
            #![trigger (tl.at)(p, j)]
            (tl.kept)(p) && 0 <= j < tr.len ==> agrees((tr.pm)(j), t2.ept_history(p)[(tl.at)(p, j)])
                && C::dead_ok(
                (tr.pm)(j),
                dead_at::<C::F>(
                    t2.ept_history(p),
                    (tl.n)(p),
                    (tl.at)(p, j),
                    C::root(eptp2(p)),
                    self.dead()(p),
                    dead2(p),
                ),
            )
        &&& forall|p: PartitionId, k: int|
            (tl.kept)(p) && (tl.n)(p) < k <= (tl.n2)(p) ==> agrees(
                #[trigger] pms(p, k),
                t2.ept_history(p)[k],
            )
        &&& forall|p: PartitionId, k: int, t: u64|
            (tl.kept)(p) && (tl.n)(p) <= k < (tl.n2)(p) && #[trigger] dropped::<C::F>(
                t2.ept_history(p),
                k,
                C::root(eptp2(p)),
                4,
                t,
            ) ==> dead2(p).contains(t)
        &&& forall|j: int|
            0 <= j < tr.len && #[trigger] (tr.steps)(j) is Fill ==> match (tr.ls)(j).phase {
                Phase::Inside { p: q } => self.ept_partition(q) || t2.ept_partition(q),
                _ => true,
            }
    }

    /// A hold of the table's lock took table `self`, which refines `st` with the shootdown
    /// protocol in state `s`, to table `t2`, which refines `st2` with the protocol in state `s2`,
    /// keeping what the run loop needs (`kept`) and leaving each EPT `settled`. EPT pointers `eptp`
    /// and `eptp2` locate the partitions' EPTs before and after, and agree on self's partitions.
    pub open(in crate::partition) spec fn hold_tables<C: CacheModel>(
        &self,
        t2: Self,
        st: State,
        st2: State,
        s: ShootdownProtocol::State,
        s2: ShootdownProtocol::State,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        eptp2: spec_fn(PartitionId) -> u64,
    ) -> bool {
        &&& self.refines(st)
        &&& protocol_ok(s)
        &&& self.agrees(s)
        &&& self.eptps_ok::<C>(eptp, caps)
        &&& t2.refines(st2)
        &&& protocol_ok(s2)
        &&& t2.agrees(s2)
        &&& t2.eptps_ok::<C>(eptp2, caps)
        &&& kept(t2, *self)
        &&& forall|p: PartitionId| #[trigger] t2.ept_partition(p) ==> t2.settled(p)
        &&& forall|p: PartitionId| #[trigger] self.ept_partition(p) ==> eptp2(p) == eptp(p)
    }

    /// What CPU `d` caches at the end of a hold of a live pair `(p, g)` of a partition that the
    /// hold keeps is what hv-paging's model allows, with no table dead (`lemma_hold_pair`): the
    /// pair is current, so its generation began after every drop. Its cache's tags start paired
    /// with the pointers `eptp2`.
    proof fn lemma_hold_cpu_pair<C: CacheModel<F = A::F>>(
        &self,
        t2: Self,
        st: State,
        st2: State,
        s: ShootdownProtocol::State,
        s2: ShootdownProtocol::State,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        eptp2: spec_fn(PartitionId) -> u64,
        d: nat,
        tr: CpuTrace<C>,
        tl: Timeline,
        dead2: spec_fn(PartitionId) -> Set<u64>,
        pms: spec_fn(PartitionId, int) -> PhysMem,
        p: PartitionId,
        g: nat,
    )
        requires
            self.hold_tables::<C>(t2, st, st2, s, s2, caps, eptp, eptp2),
            s.local.contains_key(d),
            s2.local.contains_key(d),
            self.cpu_ok::<C>(s.local[d], s.gens, (tr.tlbs)(0), self.dead(), caps, eptp),
            tags_paired::<C>((tr.ls)(0), (tr.tlbs)(0), eptp2),
            runs_paired((tr.ls)(0)),
            tr.ok(caps, eptp2),
            tl.ok(tr),
            self.hold_timeline(t2, s, tl),
            self.hold_ok(t2, tr, tl, eptp2, dead2, pms),
            (tr.ls)(0) == s.local[d],
            (tr.ls)(tr.len) == s2.local[d],
            s2.local[d].tlb.contains((p, g)),
            live_pair(s2.local[d], s2.gens, p, g),
            t2.same_partition(*self, p),
        ensures
            C::ok(
                (tr.tlbs)(tr.len),
                t2.ept_history(p),
                t2.ept_history(p).len() - 1,
                t2.start(p, g),
                t2.dead()(p),
                caps,
                eptp2(p),
            ),
    {
        let h = self.ept_history(p);
        let h2 = t2.ept_history(p);
        let l0 = s.local[d];
        let root = C::root(eptp2(p));
        t2.lemma_pair_live(st2, s2, d, p, g);
        t2.lemma_live_current(st2, s2, d, p, g);
        self.cpus.lemma_view();
        t2.cpus.lemma_view();
        assert(self.ept_partition(p));
        assert(t2.ept_kept(*self, p));
        assert(l0.ok(s.gens, s.last));
        assert(s.ops.contains_key(p));
        assert(s.gens[p] == self.generation(p));
        assert(root as nat == t2.ept_root(p));
        assert(root == t2.ept_rta(p));
        // What the CPU cached at the start for its live pairs of p, on h2's prefix.
        assert forall|t: nat| #[trigger]
            l0.tlb.contains((p, t)) && live_pair(l0, tl.gens0, p, t) implies C::ok(
            (tr.tlbs)(0),
            h2,
            (tl.n)(p),
            (tl.start)(p, t),
            self.dead()(p),
            caps,
            eptp2(p),
        ) by {
            assert(C::ok(
                (tr.tlbs)(0),
                h,
                h.len() - 1,
                self.start(p, t),
                self.dead()(p),
                caps,
                eptp(p),
            ));
            self.lemma_pair_live(st, s, d, p, t);
            assert(t2.start(p, t) == self.start(p, t));
            assert(0 <= self.start(p, t) < h.len());
            assert forall|k: int| 0 <= k <= h.len() - 1 implies #[trigger] h2[k] == h[k] by {}
            C::lemma_ok_prefix(
                (tr.tlbs)(0),
                h,
                h2,
                h.len() - 1,
                self.start(p, t),
                self.dead()(p),
                caps,
                eptp(p),
            );
        }
        // The quarantine is empty at both ends.
        assert forall|t: u64| #[trigger] self.dead()(p).contains(t) implies dead2(p).contains(t)
            && t2.dead()(p).contains(t) by {
            self.lemma_quiet_dead(st, p, t);
        }
        // No table left p's EPT since g, its current generation, began.
        assert(t2.settled(p));
        assert forall|k: int, t: u64|
            (tl.start)(p, g) <= k < (tl.n2)(p) && #[trigger] dropped::<C::F>(
                h2,
                k,
                root,
                4,
                t,
            ) implies t2.dead()(p).contains(t) by {
            assert(g == t2.generation(p));
        }
        // Each generation of p up to its last began at a memory from which hv's changes are
        // disciplined, and those up to the hold's start, by its first memory.
        assert forall|t: nat| t <= s2.gens[p] implies 0 <= #[trigger] (tl.start)(p, t) <= (tl.n2)(p)
            && disciplined::<C::F>(
            h2,
            (tl.start)(p, t),
            root,
            4,
            t2.ept_max_leaf(p),
            t2.ept_max_phys(p),
        ) by {
            assert(t2.ept_disciplined(p, t2.start(p, t)));
        }
        assert forall|t: nat| t <= tl.gens0[p] implies #[trigger] (tl.start)(p, t) <= (tl.n)(p) by {
            assert(t2.start(p, t) == self.start(p, t));
            assert(self.start(p, t) < h.len());
        }
        // A fill's context is p's EPT pointer, or another partition's, whose root differs.
        self.lemma_roots();
        t2.lemma_roots();
        assert forall|j: int| 0 <= j < tr.len && #[trigger] (tr.steps)(j) is Fill implies match (
        tr.ls)(j).phase {
            Phase::Inside { p: q } => q == p || C::root(eptp2(q)) != root,
            _ => true,
        } by {
            if let Phase::Inside { p: q } = (tr.ls)(j).phase {
                if q != p {
                    if t2.ept_partition(q) {
                        assert(t2.ept_root(q) != t2.ept_root(p));
                    } else {
                        assert(self.ept_partition(q));
                        assert(self.ept_root(q) != self.ept_root(p));
                        assert(self.ept_root(p) == t2.ept_root(p));
                    }
                }
            }
        }
        lemma_hold_pair(
            tr,
            caps,
            eptp2,
            tl,
            p,
            g,
            s2.gens,
            h2,
            self.dead()(p),
            dead2(p),
            t2.dead()(p),
            t2.ept_max_leaf(p),
            t2.ept_max_phys(p),
            |k: int| pms(p, k),
        );
    }

    /// What CPU `d` caches at the end of a hold, through which `tr` traces it with timeline
    /// `tl`, is what hv-paging's model allows for the table that the hold left (`cpu_ok`), when
    /// it holds no pair of a partition that the hold created, which has no VPs yet:
    /// - its tags stay paired (`lemma_hold_tags`), with the pointers that it held pairs of at the
    ///   start, of self's partitions, which `eptp2` keeps;
    /// - it caches nothing under the root of a partition that it holds no pair of, since its pairs
    ///   are of t2's partitions, whose roots differ (`lemma_unpaired`);
    /// - each of its live pairs is of a partition that the hold keeps (`lemma_hold_cpu_pair`).
    pub(in crate::partition) proof fn lemma_hold_cpu<C: CacheModel<F = A::F>>(
        &self,
        t2: Self,
        st: State,
        st2: State,
        s: ShootdownProtocol::State,
        s2: ShootdownProtocol::State,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        eptp2: spec_fn(PartitionId) -> u64,
        d: nat,
        tr: CpuTrace<C>,
        tl: Timeline,
        dead2: spec_fn(PartitionId) -> Set<u64>,
        pms: spec_fn(PartitionId, int) -> PhysMem,
    )
        requires
            self.hold_tables::<C>(t2, st, st2, s, s2, caps, eptp, eptp2),
            s.local.contains_key(d),
            s2.local.contains_key(d),
            self.cpu_ok::<C>(s.local[d], s.gens, (tr.tlbs)(0), self.dead(), caps, eptp),
            tr.ok(caps, eptp2),
            tl.ok(tr),
            self.hold_timeline(t2, s, tl),
            self.hold_ok(t2, tr, tl, eptp2, dead2, pms),
            (tr.ls)(0) == s.local[d],
            (tr.ls)(tr.len) == s2.local[d],
            forall|q: nat, g: nat| #[trigger]
                s2.local[d].tlb.contains((q, g)) ==> t2.same_partition(*self, q),
        ensures
            t2.cpu_ok::<C>(s2.local[d], s2.gens, (tr.tlbs)(tr.len), t2.dead(), caps, eptp2),
    {
        let l0 = s.local[d];
        let l2 = s2.local[d];
        let tlb2 = (tr.tlbs)(tr.len);
        // The tags: each pair at the start is of one of self's partitions, whose pointer stays.
        assert forall|r: u64| paired::<C>(l0, eptp, r) implies #[trigger] paired::<C>(
            l0,
            eptp2,
            r,
        ) by {
            let (q, g) = choose|q: PartitionId, g: nat| #[trigger]
                l0.tlb.contains((q, g)) && C::root(eptp(q)) == r;
            self.lemma_pair_live(st, s, d, q, g);
            assert(l0.tlb.contains((q, g)));
        }
        assert(tags_paired::<C>(l0, (tr.tlbs)(0), eptp));
        C::lemma_tagged_more(
            (tr.tlbs)(0),
            |r: u64| paired::<C>(l0, eptp, r),
            |r: u64| paired::<C>(l0, eptp2, r),
        );
        assert(tags_paired::<C>(l0, (tr.tlbs)(0), eptp2));
        assert(runs_paired(l0)) by {
            assert(l0.ok(s.gens, s.last));
        }
        lemma_hold_tags(tr, caps, eptp2, tr.len);
        // A partition that the CPU holds no pair of: nothing under its root.
        t2.lemma_roots();
        assert forall|p: PartitionId| #[trigger]
            l2.clean(p) && t2.ept_partition(p) implies tlb_clean::<C>(tlb2, eptp2(p)) by {
            assert forall|q: PartitionId, g: nat| #[trigger]
                l2.tlb.contains((q, g)) implies C::root(eptp2(q)) != C::root(eptp2(p)) by {
                t2.lemma_pair_live(st2, s2, d, q, g);
                assert(q != p);
                assert(t2.ept_root(q) != t2.ept_root(p));
            }
            lemma_unpaired::<C>(l2, tlb2, eptp2, p);
        }
        // Each live pair.
        assert forall|p: PartitionId, g: nat| #[trigger]
            l2.tlb.contains((p, g)) && live_pair(l2, s2.gens, p, g) implies C::ok(
            tlb2,
            t2.ept_history(p),
            t2.ept_history(p).len() - 1,
            t2.start(p, g),
            t2.dead()(p),
            caps,
            eptp2(p),
        ) by {
            self.lemma_hold_cpu_pair::<C>(
                t2,
                st,
                st2,
                s,
                s2,
                caps,
                eptp,
                eptp2,
                d,
                tr,
                tl,
                dead2,
                pms,
                p,
                g,
            );
        }
    }
}

} // verus!
