// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a finalized 0303h's return reads, for T6: the holds that its visits take of the visited
//! VPs, each as its own visit found it. A scan visits its partition's members in ascending index
//! order, from the lowest, and skips none below the last one that it visits. So two scans of the
//! same members visit the same VPs in the same order as far as both run, and they run equally far
//! when their visits find the VPs alike: a lowest-priority scan stops only on what its visits
//! found. Whether a receiver drops the interrupt follows from the receiver alone, so the wake set
//! doesn't depend on which receipt each receiver took.
use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;
use hv_hwspec::lapic::local::{Pin, Signal, lint_allows};
use hv_hwspec::msr::ApicMode;

use super::super::proofs::lemma_least;
use super::super::{lint_receipt, takes};
use super::spec::{execution, wakes};
use super::{Hold, Request, Visit};
use crate::env::fixed_receipt;
use crate::hypercall::{Hypercall, InterruptKind, Outcome};
use crate::prim::*;
use crate::state::*;
use crate::system::{Step, next};

verus! {

/// T7's finalized call returns what a scan of its partition's VPs gives: its holds are the scan's,
/// and its return carries the outcome of those holds and their receipts.
pub proof fn lemma_execution_scan(
    q: Request,
    pre: State,
    post: State,
    cpu: CpuId,
    p: PartitionId,
    outcome: Outcome,
    len: nat,
    holds: Map<VpIndex, Hold>,
)
    requires
        execution(pre, post, cpu, Hypercall::Simple { call: q.call(p) }, outcome, len, holds),
    ensures
        exists|visits: Seq<Visit>, took: Map<VpIndex, (nat, Receipt)>, end: State| #[trigger]
            q.steps(pre, end, cpu, p, visits, holds, took) && outcome == q.outcome(holds, took),
{
    reveal(execution);
}

/// Each visit of a walk holds the visited VP of `p` as the visit's state has it, at the visit's
/// position, and that VP exists.
proof fn lemma_walk_holds(
    q: Request,
    pre: State,
    end: State,
    cpu: CpuId,
    p: PartitionId,
    visits: Seq<Visit>,
    at: nat,
    holds: Map<VpIndex, Hold>,
    took: Map<VpIndex, (nat, Receipt)>,
)
    requires
        q.walk(pre, end, cpu, p, visits, at, holds, took),
    ensures
        forall|k: int|
            #![trigger visits[k]]
            0 <= k < visits.len() ==> {
                let vp = VpRef { partition: p, index: visits[k].index };
                &&& holds.contains_key(visits[k].index)
                &&& holds[visits[k].index].before == visits[k].before.vp(vp)
                &&& holds[visits[k].index].at == at + k
                &&& visits[k].before.has_vp(vp)
            },
        visits.len() > 0 ==> pre.partitions.contains_key(p),
    decreases visits.len(),
{
    if visits.len() > 0 {
        let v = visits[0];
        let vp = VpRef { partition: p, index: v.index };
        let take = if took.contains_key(v.index) {
            Some(took[v.index])
        } else {
            None
        };
        assert(next(v.before, v.after, Step::InterruptVisit { cpu, request: q, vp, take }));
        assert(v.before.partitions.dom() == pre.partitions.dom());
        let rest = visits.drop_first();
        lemma_walk_holds(q, v.after, end, cpu, p, rest, at + 1, holds, took);
        assert forall|k: int| 0 < k < visits.len() implies #[trigger] visits[k] == rest[k - 1] by {}
    }
}

/// A scan's holds are its visits': one per visit, the visited VP as its visit found it, at the
/// visit's position, with the receipts of the scan's run over its partition's members.
pub proof fn lemma_steps_holds(
    q: Request,
    pre: State,
    end: State,
    cpu: CpuId,
    p: PartitionId,
    visits: Seq<Visit>,
    holds: Map<VpIndex, Hold>,
    took: Map<VpIndex, (nat, Receipt)>,
)
    requires
        q.steps(pre, end, cpu, p, visits, holds, took),
    ensures
        q.complete(pre.partitions[p].vps.dom(), holds),
        q.receipts(holds, took),
        holds.dom() == visits.map_values(|v: Visit| v.index).to_set(),
        forall|k: int|
            #![trigger visits[k]]
            0 <= k < visits.len() ==> {
                let vp = VpRef { partition: p, index: visits[k].index };
                &&& holds.contains_key(visits[k].index)
                &&& holds[visits[k].index].before == visits[k].before.vp(vp)
                &&& holds[visits[k].index].at == k
                &&& visits[k].before.has_vp(vp)
            },
        visits.len() > 0 ==> pre.partitions.contains_key(p),
{
    reveal(Request::steps);
    lemma_walk_holds(q, pre, end, cpu, p, visits, 0, holds, took);
}

/// A scan visits its partition's members in ascending index order, and skips none below a VP that
/// it visits: each held VP is a member, visited at its hold's position.
pub proof fn lemma_steps_order(
    q: Request,
    pre: State,
    end: State,
    cpu: CpuId,
    p: PartitionId,
    visits: Seq<Visit>,
    holds: Map<VpIndex, Hold>,
    took: Map<VpIndex, (nat, Receipt)>,
)
    requires
        q.steps(pre, end, cpu, p, visits, holds, took),
    ensures
        forall|i: VpIndex| #[trigger]
            holds.contains_key(i) ==> {
                &&& pre.partitions[p].vps.contains_key(i)
                &&& holds[i].at < visits.len()
                &&& visits[holds[i].at as int].index == i
            },
        forall|j: int, k: int|
            #![trigger visits[j], visits[k]]
            0 <= j < k < visits.len() ==> visits[j].index < visits[k].index,
        forall|i: VpIndex, k: int|
            #![trigger pre.partitions[p].vps.contains_key(i), visits[k]]
            0 <= k < visits.len() && pre.partitions[p].vps.contains_key(i) && i < visits[k].index
                ==> holds.contains_key(i),
{
    lemma_steps_holds(q, pre, end, cpu, p, visits, holds, took);
    let f = |v: Visit| v.index;
    assert forall|i: VpIndex| #[trigger] holds.contains_key(i) implies {
        &&& pre.partitions[p].vps.contains_key(i)
        &&& holds[i].at < visits.len()
        &&& visits[holds[i].at as int].index == i
    } by {
        assert(visits.map_values(f).contains(i));
        let k = choose|k: int| 0 <= k < visits.len() && visits.map_values(f)[k] == i;
        assert(visits[k].index == i);
    }
    assert forall|j: int, k: int|
        #![trigger visits[j], visits[k]]
        0 <= j < k < visits.len() implies visits[j].index < visits[k].index by {
        let (a, b) = (visits[j].index, visits[k].index);
        assert(holds[a].at == j && holds[b].at == k);
        if b < a {
            assert(holds[b].at < holds[a].at);
        }
    }
    assert forall|i: VpIndex, k: int|
        #![trigger pre.partitions[p].vps.contains_key(i), visits[k]]
        0 <= k < visits.len() && pre.partitions[p].vps.contains_key(i) && i
            < visits[k].index implies holds.contains_key(i) by {
        assert(holds.contains_key(visits[k].index));
    }
}

/// Two scans of the same members visit the same VPs in the same order, as far as both run.
proof fn lemma_aligned(
    q: Request,
    p: PartitionId,
    s1: State,
    e1: State,
    c1: CpuId,
    v1: Seq<Visit>,
    h1: Map<VpIndex, Hold>,
    t1: Map<VpIndex, (nat, Receipt)>,
    s2: State,
    e2: State,
    c2: CpuId,
    v2: Seq<Visit>,
    h2: Map<VpIndex, Hold>,
    t2: Map<VpIndex, (nat, Receipt)>,
    n: int,
)
    requires
        q.steps(s1, e1, c1, p, v1, h1, t1),
        q.steps(s2, e2, c2, p, v2, h2, t2),
        s1.partitions[p].vps.dom() == s2.partitions[p].vps.dom(),
        0 <= n <= v1.len(),
        n <= v2.len(),
    ensures
        forall|k: int| #![trigger v1[k], v2[k]] 0 <= k < n ==> v1[k].index == v2[k].index,
    decreases n,
{
    if n > 0 {
        lemma_aligned(q, p, s1, e1, c1, v1, h1, t1, s2, e2, c2, v2, h2, t2, n - 1);
        lemma_steps_holds(q, s1, e1, c1, p, v1, h1, t1);
        lemma_steps_holds(q, s2, e2, c2, p, v2, h2, t2);
        lemma_steps_order(q, s1, e1, c1, p, v1, h1, t1);
        lemma_steps_order(q, s2, e2, c2, p, v2, h2, t2);
        let k = n - 1;
        let (a, b) = (v1[k].index, v2[k].index);
        if a < b {
            assert(s2.partitions[p].vps.contains_key(a));
            let j = h2[a].at as int;
            assert(v2[j].index == a);
            if j > k {
                assert(v2[k].index < v2[j].index);
            }
            assert(v1[j].index == v2[j].index);
            assert(v1[j].index < v1[k].index);
        } else if b < a {
            assert(s1.partitions[p].vps.contains_key(b));
            let j = h1[b].at as int;
            assert(v1[j].index == b);
            if j > k {
                assert(v1[k].index < v1[j].index);
            }
            assert(v1[j].index == v2[j].index);
            assert(v2[j].index < v2[k].index);
        }
    }
}

/// A scan doesn't stop short of another of the same members whose visits found the partition's
/// VPs alike: a lowest-priority scan stops at the first enabled match that it found, which the
/// other found too.
proof fn lemma_no_shorter(
    q: Request,
    p: PartitionId,
    s1: State,
    e1: State,
    c1: CpuId,
    v1: Seq<Visit>,
    h1: Map<VpIndex, Hold>,
    t1: Map<VpIndex, (nat, Receipt)>,
    s2: State,
    e2: State,
    c2: CpuId,
    v2: Seq<Visit>,
    h2: Map<VpIndex, Hold>,
    t2: Map<VpIndex, (nat, Receipt)>,
)
    requires
        q.steps(s1, e1, c1, p, v1, h1, t1),
        q.steps(s2, e2, c2, p, v2, h2, t2),
        s1.partitions[p].vps.dom() == s2.partitions[p].vps.dom(),
        forall|k: int|
            #![trigger v1[k], v2[k]]
            0 <= k < v1.len() && k < v2.len() ==> v1[k].before.partitions[p].vps
                == v2[k].before.partitions[p].vps,
        v1.len() < v2.len(),
    ensures
        false,
{
    let n = v1.len() as int;
    lemma_aligned(q, p, s1, e1, c1, v1, h1, t1, s2, e2, c2, v2, h2, t2, n);
    lemma_steps_holds(q, s1, e1, c1, p, v1, h1, t1);
    lemma_steps_holds(q, s2, e2, c2, p, v2, h2, t2);
    lemma_steps_order(q, s1, e1, c1, p, v1, h1, t1);
    lemma_steps_order(q, s2, e2, c2, p, v2, h2, t2);
    let members = s1.partitions[p].vps.dom();
    let b = v2[n].index;
    assert(members.contains(b));
    if h1.contains_key(b) {
        let j = h1[b].at as int;
        assert(v1[j].index == v2[j].index);
        assert(v2[j].index < v2[n].index);
    }
    lemma_least(q.enabled(h1));
    lemma_least(q.enabled(h2));
    let w = q.stop(h1).unwrap();
    assert(!h1.contains_key(b));
    assert(b > w);
    assert(q.enabled(h1).contains(w));
    let j = h1[w].at as int;
    assert(v1[j].index == v2[j].index);
    assert(h1[w].before == h2[w].before);
    assert(q.enabled(h2).contains(w));
    assert(q.stop(h2).unwrap() <= w);
    assert(b <= q.stop(h2).unwrap());
}

/// Two scans of the same members, whose visits found the partition's VPs alike as far as both
/// ran, visit the same VPs in the same order and equally far, and hold them alike.
pub proof fn lemma_scans_align(
    q: Request,
    p: PartitionId,
    s1: State,
    e1: State,
    c1: CpuId,
    v1: Seq<Visit>,
    h1: Map<VpIndex, Hold>,
    t1: Map<VpIndex, (nat, Receipt)>,
    s2: State,
    e2: State,
    c2: CpuId,
    v2: Seq<Visit>,
    h2: Map<VpIndex, Hold>,
    t2: Map<VpIndex, (nat, Receipt)>,
)
    requires
        q.steps(s1, e1, c1, p, v1, h1, t1),
        q.steps(s2, e2, c2, p, v2, h2, t2),
        s1.partitions.contains_key(p) == s2.partitions.contains_key(p),
        s1.partitions.contains_key(p) ==> s1.partitions[p].vps.dom() == s2.partitions[p].vps.dom(),
        forall|k: int|
            #![trigger v1[k], v2[k]]
            0 <= k < v1.len() && k < v2.len() ==> v1[k].before.partitions[p].vps
                == v2[k].before.partitions[p].vps,
    ensures
        q.receipts(h1, t1),
        q.receipts(h2, t2),
        v1.len() == v2.len(),
        forall|k: int| #![trigger v1[k], v2[k]] 0 <= k < v1.len() ==> v1[k].index == v2[k].index,
        h1.dom() == h2.dom(),
        forall|i: VpIndex| #[trigger] h1.contains_key(i) ==> h1[i].before == h2[i].before,
{
    lemma_steps_holds(q, s1, e1, c1, p, v1, h1, t1);
    lemma_steps_holds(q, s2, e2, c2, p, v2, h2, t2);
    let f = |v: Visit| v.index;
    if s1.partitions.contains_key(p) {
        if v1.len() < v2.len() {
            lemma_no_shorter(q, p, s1, e1, c1, v1, h1, t1, s2, e2, c2, v2, h2, t2);
        }
        if v2.len() < v1.len() {
            lemma_no_shorter(q, p, s2, e2, c2, v2, h2, t2, s1, e1, c1, v1, h1, t1);
        }
        lemma_aligned(q, p, s1, e1, c1, v1, h1, t1, s2, e2, c2, v2, h2, t2, v1.len() as int);
        lemma_steps_order(q, s1, e1, c1, p, v1, h1, t1);
        assert(v1.map_values(f) =~= v2.map_values(f));
        assert forall|i: VpIndex| #[trigger] h1.contains_key(i) implies h1[i].before
            == h2[i].before by {
            let k = h1[i].at as int;
            assert(v1[k].index == v2[k].index);
        }
    } else {
        assert(v1.map_values(f) =~= v2.map_values(f));
        assert(h1.dom() =~= Set::<VpIndex>::empty());
    }
}

/// Holds that observe the same VPs alike name the same receivers, and count an empty destination
/// alike: neither reads anything but the VPs as the holds found them.
pub proof fn lemma_holds_alike(q: Request, h1: Map<VpIndex, Hold>, h2: Map<VpIndex, Hold>)
    requires
        h1.dom() == h2.dom(),
        forall|i: VpIndex| #[trigger] h1.contains_key(i) ==> h1[i].before == h2[i].before,
    ensures
        q.receivers(h1) == q.receivers(h2),
        q.receivers(h1) <= h1.dom(),
        q.empty_destination(h1) == q.empty_destination(h2),
{
    assert(q.named(h1) =~= q.named(h2));
    assert(q.enabled(h1) =~= q.enabled(h2));
    lemma_least(q.enabled(h1));
    lemma_least(q.named(h1));
}

/// A pulse's LVT entry fixes the signal that it gives the processor, whatever it leaves the APIC.
proof fn lemma_lint_signal(a: Apic, mode: ApicMode, pin: Pin)
    ensures
        forall|m1: Apic, g1: Option<Signal>, m2: Apic, g2: Option<Signal>|
            #![trigger lint_allows(a, mode, pin, m1, g1), lint_allows(a, mode, pin, m2, g2)]
            lint_allows(a, mode, pin, m1, g1) && lint_allows(a, mode, pin, m2, g2) ==> g1 == g2,
{
}

/// Whether a receiver drops the VMM's interrupt follows from the receiver alone, not from the
/// receipt that it takes: a fixed receipt's from its vLAPIC's enables, and a pulse's from the
/// signal that its LVT entry gives.
proof fn lemma_dropped(
    x: Vp,
    kind: InterruptKind,
    vector: nat,
    level: bool,
    r1: (nat, Receipt),
    r2: (nat, Receipt),
)
    requires
        takes(x, kind, vector, level, r1),
        takes(x, kind, vector, level, r2),
    ensures
        (r1.1 is Dropped) == (r2.1 is Dropped),
{
    reveal(fixed_receipt);
    if let InterruptKind::Lint { pin } = kind {
        reveal(lint_receipt);
        lemma_lint_signal(crate::abi::apic::apic_of(x), crate::abi::apic::mode(x.regs), pin);
    }
}

/// Holds that observe the same VPs alike wake the same receivers, whatever receipts each took.
pub proof fn lemma_wakes_alike(
    q: Request,
    h1: Map<VpIndex, Hold>,
    t1: Map<VpIndex, (nat, Receipt)>,
    h2: Map<VpIndex, Hold>,
    t2: Map<VpIndex, (nat, Receipt)>,
)
    requires
        h1.dom() == h2.dom(),
        forall|i: VpIndex| #[trigger] h1.contains_key(i) ==> h1[i].before == h2[i].before,
        q.receipts(h1, t1),
        q.receipts(h2, t2),
    ensures
        wakes(h1, t1) == wakes(h2, t2),
{
    lemma_holds_alike(q, h1, h2);
    assert forall|i: VpIndex| #[trigger] t1.contains_key(i) implies (t1[i].1 is Dropped) == (
    t2[i].1 is Dropped) by {
        lemma_dropped(h1[i].before, q.kind, q.vector, q.level, t1[i], t2[i]);
    }
    assert(wakes(h1, t1) =~= wakes(h2, t2));
}

} // verus!
