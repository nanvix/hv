// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What `system::lemma_system_hold` takes of each CPU through a hold of the partition table's lock
//! (T4's O1, option (B') of 2026-12-04), built from facts that hold step by step, for the run
//! loop's glue:
//! - the hold's timeline, from the tables at the hold's start and end and the memory of each EPT
//!   current at each of the CPU's steps (`Partitions::timeline`, `lemma_timeline`);
//! - the tables that the hold dropped, which `hold_ok`'s drop clause takes
//!   (`Partitions::hold_drops`, `lemma_hold_drops`);
//! - the CPU's trace, segment by segment. A segment is one step (`CpuTrace::single`,
//!   `lemma_single`), such as a protocol step that one of hv-vp's port calls takes on the CPU's
//!   own dispatcher, or the fills and evictions between two of them. A segment followed by
//!   another (`CpuTrace::then`, `lemma_then`) keeps to the timeline (`Timeline::then`,
//!   `lemma_timeline_then`) and to H1 (`lemma_hold_ok_then`) when each does.

use hv_hwspec::addr::PhysMem;
use hv_hwspec::ept::{EptCaps, eptrta};
use hv_hwspec::tlb::{TlbContext, TlbState};
use hv_paging::cache::trace::dead_at;
use hv_paging::ept::cache::dead_ok;
use hv_paging::table::spec::{agrees, dropped};
use hv_shootdown::protocol::{Local, Phase, ShootdownProtocol};
use hv_spec::prim::*;
use vstd::prelude::*;
use vstd::set_lib::{lemma_int_range, set_int_range};

use super::super::*;
use super::{CpuStep, CpuTrace, Timeline, cpu_step};

verus! {

/// Every 64-bit address, as a set: the finite one from which `Partitions::hold_drops` takes the
/// tables that a hold dropped.
pub open spec fn addresses() -> Set<u64> {
    set_int_range(0, 0x1_0000_0000_0000_0000).map_by(|i: int| i as u64, |t: u64| t as int)
}

/// Every 64-bit address is in `addresses`.
pub proof fn lemma_addresses(t: u64)
    ensures
        addresses().contains(t),
{
    lemma_int_range(0, 0x1_0000_0000_0000_0000);
    set_int_range(0, 0x1_0000_0000_0000_0000).lemma_map_by_contains(
        |i: int| i as u64,
        |t: u64| t as int,
        t,
    );
}

impl<C: CacheModel> CpuTrace<C> {
    /// The trace of one step, `step`, from protocol state `l` and cache `tlb` to `l2` and `tlb2`,
    /// with physical memory `pm` and the processor's context `ctx`.
    pub open spec fn single(
        step: CpuStep,
        l: Local,
        l2: Local,
        tlb: C::State,
        tlb2: C::State,
        pm: PhysMem,
        ctx: C::Ctx,
    ) -> CpuTrace<C> {
        CpuTrace {
            ls: |j: int|
                if j < 1 {
                    l
                } else {
                    l2
                },
            tlbs: |j: int|
                if j < 1 {
                    tlb
                } else {
                    tlb2
                },
            steps: |j: int| step,
            len: 1,
            pm: |j: int| pm,
            ctx: |j: int| ctx,
        }
    }

    /// This trace, then `next`, which starts where this one ends.
    pub open spec fn then(self, next: CpuTrace<C>) -> CpuTrace<C> {
        CpuTrace {
            ls: |j: int|
                if j <= self.len {
                    (self.ls)(j)
                } else {
                    (next.ls)(j - self.len)
                },
            tlbs: |j: int|
                if j <= self.len {
                    (self.tlbs)(j)
                } else {
                    (next.tlbs)(j - self.len)
                },
            steps: |j: int|
                if j < self.len {
                    (self.steps)(j)
                } else {
                    (next.steps)(j - self.len)
                },
            len: self.len + next.len,
            pm: |j: int|
                if j < self.len {
                    (self.pm)(j)
                } else {
                    (next.pm)(j - self.len)
                },
            ctx: |j: int|
                if j < self.len {
                    (self.ctx)(j)
                } else {
                    (next.ctx)(j - self.len)
                },
        }
    }
}

impl Timeline {
    /// This timeline for a trace of `len` steps, then `next`'s for the trace that follows it: the
    /// memories current at the second trace's steps are `next`'s. The two are of the same hold.
    pub open spec fn then(self, len: int, next: Timeline) -> Timeline {
        Timeline {
            at: |p: PartitionId, j: int|
                if j < len {
                    (self.at)(p, j)
                } else {
                    (next.at)(p, j - len)
                },
            ..self
        }
    }
}

/// A step of the CPU's is a trace of it.
pub proof fn lemma_single<C: CacheModel>(
    step: CpuStep,
    l: Local,
    l2: Local,
    tlb: C::State,
    tlb2: C::State,
    pm: PhysMem,
    caps: C::Caps,
    ctx: C::Ctx,
    eptp: spec_fn(PartitionId) -> u64,
)
    requires
        cpu_step::<C>(step, l, l2, tlb, tlb2, pm, caps, ctx, eptp),
    ensures
        ({
            let tr = CpuTrace::<C>::single(step, l, l2, tlb, tlb2, pm, ctx);
            &&& tr.ok(caps, eptp)
            &&& (tr.ls)(0) == l
            &&& (tr.tlbs)(0) == tlb
            &&& (tr.ls)(tr.len) == l2
            &&& (tr.tlbs)(tr.len) == tlb2
        }),
{
    let tr = CpuTrace::<C>::single(step, l, l2, tlb, tlb2, pm, ctx);
    assert(tr.step(caps, eptp, 0));
}

/// A trace followed by another that starts where it ends is a trace from the first's start to
/// the second's end.
pub proof fn lemma_then<C: CacheModel>(
    tr: CpuTrace<C>,
    next: CpuTrace<C>,
    caps: C::Caps,
    eptp: spec_fn(PartitionId) -> u64,
)
    requires
        tr.ok(caps, eptp),
        next.ok(caps, eptp),
        (next.ls)(0) == (tr.ls)(tr.len),
        (next.tlbs)(0) == (tr.tlbs)(tr.len),
    ensures
        tr.then(next).ok(caps, eptp),
        tr.then(next).len == tr.len + next.len,
        (tr.then(next).ls)(0) == (tr.ls)(0),
        (tr.then(next).tlbs)(0) == (tr.tlbs)(0),
        (tr.then(next).ls)(tr.then(next).len) == (next.ls)(next.len),
        (tr.then(next).tlbs)(tr.then(next).len) == (next.tlbs)(next.len),
{
    let both = tr.then(next);
    assert forall|j: int| 0 <= j < both.len implies #[trigger] both.step(caps, eptp, j) by {
        if j < tr.len {
            assert(tr.step(caps, eptp, j));
        } else {
            let i = j - tr.len;
            assert(next.step(caps, eptp, i));
            assert((both.ls)(j) == (next.ls)(i));
            assert((both.tlbs)(j) == (next.tlbs)(i));
            assert((both.ls)(j + 1) == (next.ls)(i + 1));
            assert((both.tlbs)(j + 1) == (next.tlbs)(i + 1));
        }
    }
}

/// A trace followed by another keeps to the timeline of the two when each keeps to its own, of
/// the same hold, and the memories current at the second's steps are no earlier than those at
/// the first's.
pub proof fn lemma_timeline_then<C: CacheModel>(
    tl: Timeline,
    next: Timeline,
    tr: CpuTrace<C>,
    tr2: CpuTrace<C>,
)
    requires
        tl.ok(tr),
        next.ok(tr2),
        0 <= tr.len,
        0 <= tr2.len,
        next == (Timeline { at: next.at, ..tl }),
        forall|p: PartitionId|
            (tl.kept)(p) && 0 < tr.len && 0 < tr2.len ==> #[trigger] (tl.at)(p, tr.len - 1) <= (
            next.at)(p, 0),
    ensures
        tl.then(tr.len, next).ok(tr.then(tr2)),
{
    let both = tr.then(tr2);
    let tlb = tl.then(tr.len, next);
    assert forall|p: PartitionId, j: int| (tlb.kept)(p) && 0 <= j < both.len implies (tlb.n)(p)
        <= #[trigger] (tlb.at)(p, j) <= (tlb.n2)(p) by {
        if j < tr.len {
            assert((tl.at)(p, j) == (tlb.at)(p, j));
        } else {
            assert((next.at)(p, j - tr.len) == (tlb.at)(p, j));
        }
    }
    assert forall|p: PartitionId, i: int, j: int|
        (tlb.kept)(p) && 0 <= i <= j < both.len implies #[trigger] (tlb.at)(p, i) <= #[trigger] (
    tlb.at)(p, j) by {
        if j < tr.len {
            assert((tl.at)(p, i) <= (tl.at)(p, j));
        } else if i >= tr.len {
            assert((next.at)(p, i - tr.len) <= (next.at)(p, j - tr.len));
        } else {
            assert((tl.at)(p, i) <= (tl.at)(p, tr.len - 1));
            assert((tl.at)(p, tr.len - 1) <= (next.at)(p, 0));
            assert((next.at)(p, 0) <= (next.at)(p, j - tr.len));
        }
    }
    assert forall|j: int| #![trigger (both.steps)(j)] 0 <= j < both.len implies match (both.steps)(
        j,
    ) {
        CpuStep::Check { q, g } => (tlb.kept)(q) ==> tlb.gens0[q] <= g && (tlb.start)(q, g) <= (
        tlb.at)(q, j),
        _ => true,
    } by {
        if j < tr.len {
            assert((tr.steps)(j) == (both.steps)(j));
            if let CpuStep::Check { q, g } = (both.steps)(j) {
                assert((tl.at)(q, j) == (tlb.at)(q, j));
            }
        } else {
            let i = j - tr.len;
            assert((tr2.steps)(i) == (both.steps)(j));
            if let CpuStep::Check { q, g } = (both.steps)(j) {
                assert((next.at)(q, i) == (tlb.at)(q, j));
            }
        }
    }
}

impl<A: AddressSpace<F = Ept>, S: Shootdown, E: RootEpt<F = Ept>, I: Iommu, V: Vps> Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    /// The timeline of a hold from table `self` to table `t2`, with `s` the shootdown protocol's
    /// state at the hold's start, and `at(p, j)` the memory of partition `p`'s EPT current at a
    /// CPU's step `j`: the rest follows from the tables (`hold_timeline`).
    pub open(in crate::partition) spec fn timeline(
        &self,
        t2: Self,
        s: ShootdownProtocol::State,
        at: spec_fn(PartitionId, int) -> int,
    ) -> Timeline {
        Timeline {
            at,
            n: |p: PartitionId| self.ept_history(p).len() - 1,
            n2: |p: PartitionId| t2.ept_history(p).len() - 1,
            kept: |p: PartitionId| t2.same_partition(*self, p),
            gens0: s.gens,
            start: |p: PartitionId, g: nat| t2.start(p, g),
        }
    }

    /// A hold's timeline is `timeline`'s, whatever the memories current at a CPU's steps.
    pub(in crate::partition) proof fn lemma_timeline(
        &self,
        t2: Self,
        s: ShootdownProtocol::State,
        at: spec_fn(PartitionId, int) -> int,
    )
        ensures
            self.hold_timeline(t2, s, self.timeline(t2, s, at)),
    {
    }

    /// The tables that a hold from table `self` to table `t2` dropped from each EPT, with `eptp2`
    /// the EPT pointers at the hold's end: those that its changes, from self's last memory to t2's,
    /// gave up.
    pub open(in crate::partition) spec fn hold_drops(
        &self,
        t2: Self,
        eptp2: spec_fn(PartitionId) -> u64,
    ) -> spec_fn(PartitionId) -> Set<u64> {
        |p: PartitionId|
            addresses().filter(
                |t: u64|
                    exists|k: int|
                        self.ept_history(p).len() - 1 <= k < t2.ept_history(p).len() - 1
                            && #[trigger] dropped::<Ept>(
                            t2.ept_history(p),
                            k,
                            eptrta(eptp2(p)),
                            4,
                            t,
                        ),
            )
    }

    /// `hold_drops` holds every table that the hold dropped from an EPT that it kept, as
    /// `hold_ok`'s drop clause takes.
    pub(in crate::partition) proof fn lemma_hold_drops(
        &self,
        t2: Self,
        s: ShootdownProtocol::State,
        at: spec_fn(PartitionId, int) -> int,
        eptp2: spec_fn(PartitionId) -> u64,
    )
        ensures
            ({
                let tl = self.timeline(t2, s, at);
                let dead2 = self.hold_drops(t2, eptp2);
                forall|p: PartitionId, k: int, t: u64|
                    (tl.kept)(p) && (tl.n)(p) <= k < (tl.n2)(p) && #[trigger] dropped::<Ept>(
                        t2.ept_history(p),
                        k,
                        eptrta(eptp2(p)),
                        4,
                        t,
                    ) ==> dead2(p).contains(t)
            }),
    {
        let dead2 = self.hold_drops(t2, eptp2);
        assert forall|p: PartitionId, k: int, t: u64|
            self.ept_history(p).len() - 1 <= k < t2.ept_history(p).len() - 1
                && #[trigger] dropped::<Ept>(
                t2.ept_history(p),
                k,
                eptrta(eptp2(p)),
                4,
                t,
            ) implies dead2(p).contains(t) by {
            lemma_addresses(t);
        }
    }

    /// What `hold_ok` takes of a trace followed by another holds when it holds of each, with the
    /// two timelines of the same hold.
    pub(in crate::partition) proof fn lemma_hold_ok_then(
        &self,
        t2: Self,
        tr: CpuTrace<EptCache>,
        tr2: CpuTrace<EptCache>,
        tl: Timeline,
        next: Timeline,
        eptp2: spec_fn(PartitionId) -> u64,
        dead2: spec_fn(PartitionId) -> Set<u64>,
        pms: spec_fn(PartitionId, int) -> PhysMem,
    )
        requires
            self.hold_ok(t2, tr, tl, eptp2, dead2, pms),
            self.hold_ok(t2, tr2, next, eptp2, dead2, pms),
            0 <= tr.len,
            0 <= tr2.len,
            next == (Timeline { at: next.at, ..tl }),
            (tr2.ls)(0) == (tr.ls)(tr.len),
        ensures
            self.hold_ok(t2, tr.then(tr2), tl.then(tr.len, next), eptp2, dead2, pms),
    {
        let both = tr.then(tr2);
        let tlb = tl.then(tr.len, next);
        assert forall|p: PartitionId, j: int|
            #![trigger (tlb.at)(p, j)]
            (tlb.kept)(p) && 0 <= j < both.len implies agrees(
            (both.pm)(j),
            t2.ept_history(p)[(tlb.at)(p, j)],
        ) && dead_ok(
            (both.pm)(j),
            dead_at::<Ept>(
                t2.ept_history(p),
                (tlb.n)(p),
                (tlb.at)(p, j),
                eptrta(eptp2(p)),
                self.dead()(p),
                dead2(p),
            ),
        ) by {
            if j < tr.len {
                assert((tl.at)(p, j) == (tlb.at)(p, j));
            } else {
                assert((next.at)(p, j - tr.len) == (tlb.at)(p, j));
            }
        }
        assert forall|j: int|
            0 <= j < both.len && #[trigger] (both.steps)(j) is Fill implies match (both.ls)(
            j,
        ).phase {
            Phase::Inside { p: q } => self.ept_partition(q) || t2.ept_partition(q),
            _ => true,
        } by {
            if j < tr.len {
                assert((tr.steps)(j) is Fill);
            } else {
                assert((tr2.steps)(j - tr.len) is Fill);
                assert((both.ls)(j) == (tr2.ls)(j - tr.len));
            }
        }
    }
}

} // verus!
