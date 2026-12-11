// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::super::proofs::lemma_least;
use super::super::{delivered, input_valid, least, lowest, named, receivers, results, woken};
use super::spec::{execution, wakes};
use super::{Hold, Request, Visit};
use crate::abi::apic::{apic_of, software_enabled, svr};
use crate::abi::{decode::Inputs, encode};
use crate::env::{fixed_receipt, proofs::lemma_runs_settle_refl, runs_settle};
use crate::hypercall::{Hypercall, Outcome, hypercall, returned, root_caller, valid};
use crate::invariant::inv;
use crate::prim::*;
use crate::state::*;
use crate::system::{Step, next};

verus! {

/// Lift a VP from a complete scan to a legal system step at *its own* pre-state. In particular,
/// a named VP that takes nothing is a disabled lowest-priority candidate, not an enabled miss.
pub proof fn lemma_visit(
    q: Request,
    s: State,
    cpu: CpuId,
    vp: VpRef,
    members: Set<VpIndex>,
    h: Map<VpIndex, Hold>,
    t: Map<VpIndex, (nat, Receipt)>,
)
    requires
        root_caller(s, cpu),
        valid(s, q.call(vp.partition)),
        s.partitions[vp.partition].phase is Finalized,
        s.has_vp(vp),
        q.run(vp.partition, members, h, t),
        h.contains_key(vp.index),
        s.vp(vp) == h[vp.index].before,
    ensures
        next(
            s,
            s.with_vp(vp, h[vp.index].after),
            Step::InterruptVisit {
                cpu,
                request: q,
                vp,
                take: if t.contains_key(vp.index) {
                    Some(t[vp.index])
                } else {
                    None
                },
            },
        ),
{
    let i = vp.index;
    reveal(Request::allows);
    if !t.contains_key(i) {
        if q.named(h).contains(i) && software_enabled(s.vp(vp).regs) {
            assert(q.enabled(h).contains(i));
            lemma_least(q.enabled(h));
            let w = q.stop(h).unwrap();
            assert(w <= i);
            assert(i <= w);
        }
        assert(s.with_vp(vp, s.vp(vp)).partitions[vp.partition].vps
            =~= s.partitions[vp.partition].vps);
        assert(s.with_vp(vp, s.vp(vp)).partitions =~= s.partitions);
    } else if q.kind is LowestPriority {
        lemma_least(q.enabled(h));
        lemma_least(q.named(h));
    }
}

/// Supply T7's witness from the visits and the root's return. The scan's start and end need not
/// agree on the receivers, their receipts, or their activity.
pub proof fn lemma_execution(
    q: Request,
    pre: State,
    end: State,
    post: State,
    cpu: CpuId,
    p: PartitionId,
    len: nat,
    visits: Seq<Visit>,
    h: Map<VpIndex, Hold>,
    t: Map<VpIndex, (nat, Receipt)>,
)
    requires
        root_caller(pre, cpu),
        valid(pre, q.call(p)),
        pre.partitions[p].phase is Finalized,
        q.steps(pre, end, cpu, p, visits, h, t),
        next(
            end,
            post,
            Step::InterruptReturn { cpu, request: q, partition: p, outcome: q.outcome(h, t), len },
        ),
    ensures
        execution(pre, post, cpu, Hypercall::Simple { call: q.call(p) }, q.outcome(h, t), len, h),
{
    reveal(execution);
}

/// A finalized success cannot use the atomic path, even if its inputs happened to be stable.
/// Its wire bits and accounting decision come from the supplied holds, not from either endpoint.
pub proof fn lemma_scan_output(
    q: Request,
    pre: State,
    post: State,
    cpu: CpuId,
    p: PartitionId,
    out: Outcome,
    len: nat,
    h: Map<VpIndex, Hold>,
    i: Inputs,
)
    requires
        execution(pre, post, cpu, Hypercall::Simple { call: q.call(p) }, out, len, h),
    ensures
        !hypercall(pre, post, cpu, Hypercall::Simple { call: q.call(p) }, out, len),
        encode::output_page(pre, i, q.call(p), out.out[0]) == encode::wake_set(
            wakes(h, out.out[0]->took),
        ),
        out.out[0]->empty_destination == q.empty_destination(h),
{
    reveal(execution);
}

/// The empty history has no outstanding hold or receiver. Its only interval is a settle.
proof fn lemma_empty_steps(q: Request, s: State, cpu: CpuId, p: PartitionId)
    requires
        input_valid(q.kind, q.logical, q.vector),
        s.partitions[p].vps.dom().is_empty(),
        runs_settle(s, s, cpu),
    ensures
        q.steps(s, s, cpu, p, Seq::empty(), Map::empty(), Map::empty()),
{
    let h = Map::<VpIndex, Hold>::empty();
    let t = Map::<VpIndex, (nat, Receipt)>::empty();
    assert(q.named(h) =~= Set::<VpIndex>::empty());
    assert(q.enabled(h) =~= Set::<VpIndex>::empty());
    lemma_least(Set::<VpIndex>::empty());
    assert(s.partitions[p].vps.dom() =~= Set::<VpIndex>::empty());
    assert(q.receivers(h) =~= t.dom());
    assert(q.run(p, s.partitions[p].vps.dom(), h, t));
    assert(Seq::<Visit>::empty().map_values(|v: Visit| v.index) =~= Seq::<VpIndex>::empty());
    assert(Seq::<VpIndex>::empty().to_set() =~= h.dom());
    reveal(Request::steps);
}

/// Even with no member to lock, the valid finalized call succeeds: no visit, one counted miss,
/// no wake, and exactly the ordinary return-register update.
pub proof fn lemma_empty_execution(q: Request, s: State, cpu: CpuId, p: PartitionId, len: nat)
    requires
        inv(s),
        root_caller(s, cpu),
        valid(s, q.call(p)),
        s.partitions[p].phase is Finalized,
        s.partitions[p].vps.dom().is_empty(),
    ensures
        ({
            let outcome = q.outcome(Map::empty(), Map::empty());
            &&& outcome.out[0]->empty_destination
            &&& outcome.out[0]->wake.is_empty()
            &&& execution(
                s,
                returned(s, cpu, outcome, len),
                cpu,
                Hypercall::Simple { call: q.call(p) },
                outcome,
                len,
                Map::empty(),
            )
        }),
{
    let h = Map::<VpIndex, Hold>::empty();
    let t = Map::<VpIndex, (nat, Receipt)>::empty();
    lemma_runs_settle_refl(s, cpu);
    lemma_empty_steps(q, s, cpu, p);
    assert(q.named(h) =~= Set::<VpIndex>::empty());
    assert(wakes(h, t) =~= Set::<VpIndex>::empty());
    let outcome = q.outcome(h, t);
    lemma_execution(q, s, s, returned(s, cpu, outcome, len), cpu, p, len, Seq::empty(), h, t);
}

/// The fallback's observation justifies a drop even if its VP changes state later. It is
/// neither a wake nor an empty destination. This needs no stability between holds.
pub proof fn lemma_fallback(
    q: Request,
    p: PartitionId,
    members: Set<VpIndex>,
    h: Map<VpIndex, Hold>,
    t: Map<VpIndex, (nat, Receipt)>,
    i: VpIndex,
)
    requires
        q.run(p, members, h, t),
        q.kind is LowestPriority,
        q.stop(h) is None,
        least(q.named(h)) == Some(i),
    ensures
        t.dom() == set![i],
        t[i] == (q.vector, Receipt::Dropped),
        h[i].after == h[i].before,
        wakes(h, t) == Set::<VpIndex>::empty(),
        !q.empty_destination(h),
{
    lemma_least(q.named(h));
    lemma_least(q.enabled(h));
    assert(!q.enabled(h).contains(i));
    assert(!software_enabled(h[i].before.regs));
    let s = svr(h[i].before.regs);
    assert((s & 0x100u32 == 0) == ((s as u64) & (1u64 << 8) == 0)) by (bit_vector);
    assert(!hv_hwspec::lapic::software_enabled(apic_of(h[i].before).ints));
    reveal(fixed_receipt);
    assert(t.contains_key(i));
    assert(16 <= q.vector as u8);
    assert(t[i].1 is Dropped);
    assert(wakes(h, t) =~= Set::<VpIndex>::empty());
}

/// On stable inputs an early stop cannot hide a better candidate: every lower index was
/// visited. With no enabled match the scan is complete, including the disabled fallback.
proof fn lemma_stable_receivers(q: Request, part: Partition, h: Map<VpIndex, Hold>)
    requires
        q.complete(part.vps.dom(), h),
        forall|i: VpIndex| #[trigger] h.contains_key(i) ==> h[i].before == part.vps[i],
    ensures
        q.receivers(h) == receivers(part, q.kind, q.dest, q.logical),
        q.receivers(h) <= h.dom(),
        q.empty_destination(h) == named(part, q.kind, q.dest, q.logical).is_empty(),
{
    reveal(receivers);
    let n = named(part, q.kind, q.dest, q.logical);
    let e = n.filter(|i: VpIndex| software_enabled(part.vps[i].regs));
    lemma_least(q.enabled(h));
    lemma_least(q.named(h));
    if let Some(w) = q.stop(h) {
        assert(e.contains(w));
        lemma_least(e);
        let v = least(e).unwrap();
        assert(v <= w);
        assert(h.contains_key(v));
        assert(q.enabled(h).contains(v));
        assert(lowest(part, n) == Some(w));
    } else {
        assert(q.named(h) =~= n);
        assert(q.enabled(h) =~= e);
    }
}

/// For any stable trace with the right coverage, exactly the single-state receipt maps are
/// allowed. This includes the early-stop case without demanding samples of the unvisited VPs.
pub proof fn lemma_stable_results(
    q: Request,
    part: Partition,
    h: Map<VpIndex, Hold>,
    t: Map<VpIndex, (nat, Receipt)>,
)
    requires
        q.complete(part.vps.dom(), h),
        forall|i: VpIndex| #[trigger] h.contains_key(i) ==> h[i].before == part.vps[i],
    ensures
        q.receipts(h, t) == results(part, q.kind, q.vector, q.level, q.logical, q.dest, t),
        q.receipts(h, t) ==> wakes(h, t) == woken(part, t),
        q.empty_destination(h) == named(part, q.kind, q.dest, q.logical).is_empty(),
{
    lemma_stable_receivers(q, part, h);
    reveal(results);
    if t.dom() == q.receivers(h) {
        assert forall|i: VpIndex| #[trigger] t.contains_key(i) implies h[i].before
            == part.vps[i] by {
            assert(h.contains_key(i));
        }
        assert(wakes(h, t) =~= woken(part, t));
    }
}

/// The same holds for the effects: each visited VP has the single-state post at release;
/// the call does not change any unvisited suffix.
pub proof fn lemma_stable_effect(
    q: Request,
    p: PartitionId,
    part: Partition,
    h: Map<VpIndex, Hold>,
    t: Map<VpIndex, (nat, Receipt)>,
)
    requires
        q.run(p, part.vps.dom(), h, t),
        forall|i: VpIndex| #[trigger] h.contains_key(i) ==> h[i].before == part.vps[i],
    ensures
        forall|i: VpIndex| #[trigger]
            part.vps.contains_key(i) ==> delivered(part, p, t).vps[i] == if h.contains_key(i) {
                h[i].after
            } else {
                part.vps[i]
            },
{
    lemma_stable_receivers(q, part, h);
    reveal(delivered);
}

/// Conversely, every valid single-state result has a stable trace. Construct only the prefix
/// through the first enabled match for lowest priority, not a fictional read of every VP.
pub proof fn lemma_stable_run(
    q: Request,
    p: PartitionId,
    part: Partition,
    t: Map<VpIndex, (nat, Receipt)>,
)
    requires
        input_valid(q.kind, q.logical, q.vector),
        results(part, q.kind, q.vector, q.level, q.logical, q.dest, t),
    ensures
        exists|h: Map<VpIndex, Hold>| #[trigger]
            q.run(p, part.vps.dom(), h, t) && forall|i: VpIndex| #[trigger]
                h.contains_key(i) ==> h[i].before == part.vps[i],
{
    let e = named(part, q.kind, q.dest, q.logical).filter(
        |i: VpIndex| software_enabled(part.vps[i].regs),
    );
    let stop = if q.kind is LowestPriority {
        least(e)
    } else {
        None
    };
    let members = part.vps.dom();
    let visited = match stop {
        Some(w) => members.filter(|i: VpIndex| i <= w),
        None => members,
    };
    let post = delivered(part, p, t);
    let h = Map::new(visited, |i: VpIndex| Hold { at: i, before: part.vps[i], after: post.vps[i] });
    if q.kind is LowestPriority {
        if let Some(w) = stop {
            lemma_least(e);
            assert(q.enabled(h).contains(w));
            lemma_least(q.enabled(h));
            let v = least(q.enabled(h)).unwrap();
            assert(e.contains(v));
            assert(v == w);
        } else {
            assert(q.enabled(h) =~= e);
        }
    }
    assert(q.stop(h) == stop);
    lemma_stable_results(q, part, h, t);
    reveal(delivered);
    assert(q.run(p, members, h, t));
}

} // verus!
