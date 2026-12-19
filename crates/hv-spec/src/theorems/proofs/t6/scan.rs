// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T6 for what a finalized AssertVirtualInterrupt returns (`t6_scan_returned`): two scans that
//! start in states that `p` can't tell apart, and whose visits find its view alike, visit the same
//! VPs of `p` in the same order and equally far (`interrupt::scan::reads::lemma_scans_align`),
//! and the scan's return reads only those holds (`interrupt::scan::reads`).
use vstd::prelude::*;

use super::*;
use crate::hypercall::interrupt::scan::reads::{
    lemma_holds_alike, lemma_scans_align, lemma_steps_holds, lemma_wakes_alike,
};
use crate::hypercall::interrupt::scan::{Hold, Visit};

pub mod witness;

verus! {

/// States that `p` can't tell apart hold the same VPs of `p`, if any.
proof fn lemma_view_vps(s1: State, s2: State, p: PartitionId)
    requires
        observe(s1, p) == observe(s2, p),
    ensures
        s1.partitions.contains_key(p) == s2.partitions.contains_key(p),
        s1.partitions.contains_key(p) ==> s1.partitions[p].vps == s2.partitions[p].vps,
{
    let (v, w) = (observe(s1, p), observe(s2, p));
    assert(v.partition == w.partition);
    if s1.partitions.contains_key(p) {
        let (a, b) = (s1.partitions[p], s2.partitions[p]);
        assert(Partition { ept_gen: 0, ..a }.vps == Partition { ept_gen: 0, ..b }.vps);
    }
}

/// Two scans that start in states that `p` can't tell apart, and whose visits find its view alike
/// as far as both run, visit the same VPs in the same order and equally far, and hold them alike.
proof fn lemma_scan_holds(
    p: PartitionId,
    q: InterruptRequest,
    c1: CpuId,
    s1: State,
    e1: State,
    v1: Seq<Visit>,
    h1: Map<VpIndex, Hold>,
    t1: Map<VpIndex, (nat, Receipt)>,
    c2: CpuId,
    s2: State,
    e2: State,
    v2: Seq<Visit>,
    h2: Map<VpIndex, Hold>,
    t2: Map<VpIndex, (nat, Receipt)>,
)
    requires
        q.steps(s1, e1, c1, p, v1, h1, t1),
        q.steps(s2, e2, c2, p, v2, h2, t2),
        observe(s1, p) == observe(s2, p),
        visits_alike(v1, v2, p),
    ensures
        q.receipts(h1, t1),
        q.receipts(h2, t2),
        v1.len() == v2.len(),
        forall|k: int| #![trigger v1[k], v2[k]] 0 <= k < v1.len() ==> v1[k].index == v2[k].index,
        h1.dom() == h2.dom(),
        forall|i: VpIndex| #[trigger] h1.contains_key(i) ==> h1[i].before == h2[i].before,
{
    lemma_view_vps(s1, s2, p);
    lemma_steps_holds(q, s1, e1, c1, p, v1, h1, t1);
    assert forall|k: int|
        #![trigger v1[k], v2[k]]
        0 <= k < v1.len() && k < v2.len() implies v1[k].before.partitions[p].vps
        == v2[k].before.partitions[p].vps by {
        lemma_view_vps(v1[k].before, v2[k].before, p);
    }
    lemma_scans_align(q, p, s1, e1, c1, v1, h1, t1, s2, e2, c2, v2, h2, t2);
}

/// T6 holds for what a finalized AssertVirtualInterrupt returns to a child's VMM.
pub proof fn lemma_t6_scan_returned(p: PartitionId, q: InterruptRequest)
    ensures
        t6_scan_returned(p, q),
{
    if p != ROOT {
        assert forall|
            c1: CpuId,
            s1: State,
            e1: State,
            v1: Seq<Visit>,
            h1: Map<VpIndex, Hold>,
            t1: Map<VpIndex, (nat, Receipt)>,
            c2: CpuId,
            s2: State,
            e2: State,
            v2: Seq<Visit>,
            h2: Map<VpIndex, Hold>,
            t2: Map<VpIndex, (nat, Receipt)>,
        |
            q.steps(s1, e1, c1, p, v1, h1, t1) && q.steps(s2, e2, c2, p, v2, h2, t2) && observe(
                s1,
                p,
            ) == observe(s2, p) && visits_alike(v1, v2, p) implies {
            let (o1, o2) = (q.outcome(h1, t1).out[0], q.outcome(h2, t2).out[0]);
            &&& v1.len() == v2.len()
            &&& forall|k: int|
                #![trigger v1[k], v2[k]]
                0 <= k < v1.len() ==> v1[k].index == v2[k].index
            &&& h1.dom() == h2.dom()
            &&& forall|i: VpIndex| #[trigger] h1.contains_key(i) ==> h1[i].before == h2[i].before
            &&& o1->wake == o2->wake
            &&& o1->empty_destination == o2->empty_destination
        } by {
            lemma_scan_holds(p, q, c1, s1, e1, v1, h1, t1, c2, s2, e2, v2, h2, t2);
            lemma_holds_alike(q, h1, h2);
            lemma_wakes_alike(q, h1, t1, h2, t2);
        }
    }
}

} // verus!
