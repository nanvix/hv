// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! `t6_scan_returned` isn't vacuous (`lemma_t6_scan_two_vps`): two scans of the VMM's NMI to two VPs
//! of a finalized partition, from states that differ only in other partitions' registers, meet its
//! premises, and both wake the first VP, which is halted. This holds for any states that meet the
//! lemma's premises, which it assumes rather than builds, as `lemma_empty_execution` does
//! (`interrupt::scan::proofs`).
use vstd::prelude::*;

use super::*;
use crate::env::proofs::lemma_runs_settle_refl;
use crate::exit::NMI_VECTOR;
use crate::hypercall::interrupt::scan::proofs::lemma_visit;
use crate::system::proofs::lemma_next;

verus! {

/// The VMM's NMI.
pub open spec fn nmi() -> Event {
    Event { source: IrqSource::Vmm, vector: NMI_VECTOR }
}

/// `s` once VP `i` of partition `p` took the VMM's NMI as pending.
pub open spec fn pended(s: State, p: PartitionId, i: VpIndex) -> State {
    let vp = VpRef { partition: p, index: i };
    s.with_vp(vp, received(s.vp(vp), vp, nmi(), Receipt::Pend))
}

/// The visits of a scan from `s` that gives the NMI to VP 0, then to VP 1, of partition `p`.
pub open spec fn two_visits(s: State, p: PartitionId) -> Seq<Visit> {
    let first = pended(s, p, 0);
    seq![
        Visit { index: 0, before: s, after: first },
        Visit { index: 1, before: first, after: pended(first, p, 1) },
    ]
}

/// The holds of those visits.
pub open spec fn two_holds(s: State, p: PartitionId) -> Map<VpIndex, Hold> {
    let (v, a, b) = (
        two_visits(s, p),
        VpRef { partition: p, index: 0 },
        VpRef { partition: p, index: 1 },
    );
    map![
        0nat => Hold { at: 0, before: v[0].before.vp(a), after: v[0].after.vp(a) },
        1nat => Hold { at: 1, before: v[1].before.vp(b), after: v[1].after.vp(b) }
    ]
}

/// Their receipts: each VP takes the NMI as pending.
pub open spec fn two_took() -> Map<VpIndex, (nat, Receipt)> {
    map![0nat => (NMI_VECTOR, Receipt::Pend), 1nat => (NMI_VECTOR, Receipt::Pend)]
}

/// The VMM's NMI to VPs 0 and 1 of finalized partition `p`, which its destination names, scans
/// both from `s`, in order.
proof fn lemma_two_visits(q: InterruptRequest, s: State, cpu: CpuId, p: PartitionId)
    requires
        inv(s),
        root_caller(s, cpu),
        q.kind is Nmi,
        valid(s, q.call(p)),
        s.partitions[p].phase is Finalized,
        s.partitions[p].vps.dom() == set![0nat, 1nat],
        interrupt::names(s.vp(VpRef { partition: p, index: 0 }), q.kind, q.dest, q.logical),
        interrupt::names(s.vp(VpRef { partition: p, index: 1 }), q.kind, q.dest, q.logical),
    ensures
        q.steps(
            s,
            two_visits(s, p)[1].after,
            cpu,
            p,
            two_visits(s, p),
            two_holds(s, p),
            two_took(),
        ),
{
    let (a, b) = (VpRef { partition: p, index: 0 }, VpRef { partition: p, index: 1 });
    let (v, h, t) = (two_visits(s, p), two_holds(s, p), two_took());
    let (first, end) = (v[0].after, v[1].after);
    let members = s.partitions[p].vps.dom();
    assert(first.vp(b) == s.vp(b));
    assert(q.named(h) =~= members);
    assert(t.dom() =~= q.receivers(h));
    assert(q.run(p, members, h, t));
    lemma_visit(q, s, cpu, a, members, h, t);
    lemma_next(s, first, Step::InterruptVisit { cpu, request: q, vp: a, take: Some(t[0]) });
    lemma_visit(q, first, cpu, b, members, h, t);
    lemma_next(first, end, Step::InterruptVisit { cpu, request: q, vp: b, take: Some(t[1]) });
    lemma_runs_settle_refl(s, cpu);
    lemma_runs_settle_refl(first, cpu);
    lemma_runs_settle_refl(end, cpu);
    assert(v.drop_first().drop_first() =~= Seq::<Visit>::empty());
    assert(q.walk(end, end, cpu, p, v.drop_first().drop_first(), 2, h, t));
    assert(q.walk(first, end, cpu, p, v.drop_first(), 1, h, t));
    assert(q.walk(s, end, cpu, p, v, 0, h, t));
    let f = |x: Visit| x.index;
    assert(v.map_values(f)[0] == 0 && v.map_values(f)[1] == 1);
    assert(v.map_values(f).to_set() =~= members);
    reveal(InterruptRequest::steps);
}

/// `t6_scan_returned` isn't vacuous: the VMM's NMI to VPs 0 and 1 of finalized partition `p`,
/// which its destination names, with VP 0 halted, scans both VPs from `s1` and from `s2`, states
/// that differ only in other partitions' registers. The scans start in states that `p` can't tell
/// apart, their visits find its view alike, and both wake VP 0. The states are any that meet the
/// premises, which are assumed, not built.
pub proof fn lemma_t6_scan_two_vps(
    q: InterruptRequest,
    s1: State,
    s2: State,
    cpu: CpuId,
    p: PartitionId,
)
    requires
        inv(s1),
        inv(s2),
        root_caller(s1, cpu),
        root_caller(s2, cpu),
        erase_foreign_regs(s1, p) == erase_foreign_regs(s2, p),
        q.kind is Nmi,
        valid(s1, q.call(p)),
        s1.partitions[p].phase is Finalized,
        s1.partitions[p].vps.dom() == set![0nat, 1nat],
        interrupt::names(s1.vp(VpRef { partition: p, index: 0 }), q.kind, q.dest, q.logical),
        interrupt::names(s1.vp(VpRef { partition: p, index: 1 }), q.kind, q.dest, q.logical),
        s1.vp(VpRef { partition: p, index: 0 }).activity is Halted,
    ensures
        q.steps(
            s1,
            two_visits(s1, p)[1].after,
            cpu,
            p,
            two_visits(s1, p),
            two_holds(s1, p),
            two_took(),
        ),
        q.steps(
            s2,
            two_visits(s2, p)[1].after,
            cpu,
            p,
            two_visits(s2, p),
            two_holds(s2, p),
            two_took(),
        ),
        observe(s1, p) == observe(s2, p),
        visits_alike(two_visits(s1, p), two_visits(s2, p), p),
        q.outcome(two_holds(s1, p), two_took()).out[0]->wake.contains(0),
        q.outcome(two_holds(s1, p), two_took()).out[0]->wake == q.outcome(
            two_holds(s2, p),
            two_took(),
        ).out[0]->wake,
{
    let a = VpRef { partition: p, index: 0 };
    lemma_erase_agree(s1, s2, p);
    lemma_agree_part(s1, s2, p, p);
    assert(s1.partitions[p].vps =~= s2.partitions[p].vps);
    lemma_two_visits(q, s1, cpu, p);
    lemma_two_visits(q, s2, cpu, p);
    lemma_agree_received(s1, s2, p, a, nmi(), Receipt::Pend);
    lemma_agree_observe(s1, s2, p);
    lemma_agree_observe(pended(s1, p, 0), pended(s2, p, 0), p);
    let (w1, w2) = (two_visits(s1, p), two_visits(s2, p));
    assert forall|k: int| 0 <= k < w1.len() && k < w2.len() implies #[trigger] observe(
        w1[k].before,
        p,
    ) == observe(w2[k].before, p) by {}
    lemma_t6_scan_returned(p, q);
    assert(two_took().contains_key(0));
}

/// States that agree for `p` have the same view.
proof fn lemma_agree_observe(s1: State, s2: State, p: PartitionId)
    requires
        agree(s1, s2, p),
    ensures
        observe(s1, p) == observe(s2, p),
{
    if s1.partitions.contains_key(p) {
        lemma_agree_part(s1, s2, p, p);
        assert(s1.partitions[p].vps =~= s2.partitions[p].vps);
    }
    let (v, w) = (observe(s1, p), observe(s2, p));
    assert(v.cpus =~= w.cpus);
    assert(v.domains =~= w.domains);
    assert(v.devices =~= w.devices);
    assert(v.routes =~= w.routes);
}

} // verus!
