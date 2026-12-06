// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T6 for rep calls and for hypercalls as a whole: memory reps change frames, address spaces,
//! device domains, and caches, never a VP.
use vstd::prelude::*;

use super::calls::*;
use super::*;

verus! {

/// A rep's effect keeps states agreeing.
pub proof fn lemma_t6_rep(s1: State, s2: State, p: PartitionId, r: Rep, out: Output)
    requires
        inv(s1),
        p != ROOT,
        agree(s1, s2, p),
        rep::rep_ok(s1, r, out),
    ensures
        agree(rep::rep_effect(s1, r, out), rep::rep_effect(s2, r, out), p),
{
    let (t1, t2) = (rep::rep_effect(s1, r, out), rep::rep_effect(s2, r, out));
    lemma_agree_part(s1, s2, p, ROOT);
    match r {
        Rep::Deposit { frame } => {
            let a = crate::hypercall::spec::drop_frame(s1.aspace(ROOT), frame);
            lemma_agree_shrunk(s1, s2, p, ROOT, a);
            assert(t1.domains =~= t2.domains);
            lemma_agree_fields(s1.shrunk(ROOT, a), s2.shrunk(ROOT, a), p, t1, t2);
        },
        Rep::Withdraw => {
            let (a, b) = (s1.partitions[ROOT], s2.partitions[ROOT]);
            let m = Mapping { frame: out->frame, perms: Perms::all() };
            let (a2, b2) = (
                Partition { aspace: a.aspace.insert(out->frame, m), ..a },
                Partition { aspace: b.aspace.insert(out->frame, m), ..b },
            );
            lemma_agree_with_partition(s1, s2, p, ROOT, a2, b2);
            lemma_agree_fields(s1.with_partition(ROOT, a2), s2.with_partition(ROOT, b2), p, t1, t2);
        },
        Rep::MapGpa { partition, gfn, frame, perms, large } => {
            lemma_agree_part(s1, s2, p, partition);
            let (a, b) = (s1.partitions[partition], s2.partitions[partition]);
            let (a2, b2) = if large {
                let page = Map::new(
                    memory::large_page(gfn),
                    |x: Gfn| Mapping { frame: (frame + (x - gfn)) as nat, perms },
                );
                (
                    Partition {
                        aspace: a.aspace.union_prefer_right(page),
                        large: a.large.insert(gfn),
                        ..a
                    },
                    Partition {
                        aspace: b.aspace.union_prefer_right(page),
                        large: b.large.insert(gfn),
                        ..b
                    },
                )
            } else {
                let m = Mapping { frame, perms };
                (
                    Partition { aspace: a.aspace.insert(gfn, m), ..a },
                    Partition { aspace: b.aspace.insert(gfn, m), ..b },
                )
            };
            lemma_agree_with_partition(s1, s2, p, partition, a2, b2);
            assert(t1.frames =~= t2.frames);
            let (w1, w2) = (s1.with_partition(partition, a2), s2.with_partition(partition, b2));
            lemma_agree_fields(w1, w2, p, t1, t2);
        },
        Rep::UnmapGpa { partition, gfn, large } => {
            lemma_agree_part(s1, s2, p, partition);
            if large && memory::maps_any(s1, partition, gfn) {
                assert(memory::maps_any(s2, partition, gfn));
                let a = s1.aspace(partition).remove_keys(memory::large_page(gfn));
                lemma_agree_shrunk(s1, s2, p, partition, a);
                let (h1, h2) = (s1.shrunk(partition, a), s2.shrunk(partition, a));
                lemma_agree_part(h1, h2, p, partition);
                let (x, y) = (h1.partitions[partition], h2.partitions[partition]);
                let (x2, y2) = (
                    Partition { large: s1.partitions[partition].large.remove(gfn), ..x },
                    Partition { large: s2.partitions[partition].large.remove(gfn), ..y },
                );
                lemma_agree_with_partition(h1, h2, p, partition, x2, y2);
                assert(t1.frames =~= t2.frames);
                assert(t1.domains =~= t2.domains);
                assert(t1.iotlb =~= t2.iotlb);
                let (w1, w2) = (h1.with_partition(partition, x2), h2.with_partition(partition, y2));
                lemma_agree_fields(w1, w2, p, t1, t2);
            } else if large {
                assert(!memory::maps_any(s2, partition, gfn));
            } else if memory::unmap_valid(s1, partition, gfn) {
                let a = s1.aspace(partition).remove(gfn);
                lemma_agree_shrunk(s1, s2, p, partition, a);
                assert(t1.domains =~= t2.domains);
                assert(t1.iotlb =~= t2.iotlb);
                lemma_agree_fields(s1.shrunk(partition, a), s2.shrunk(partition, a), p, t1, t2);
            }
        },
        Rep::ProtectGpa { partition, gfn, perms, large } => {
            lemma_agree_part(s1, s2, p, partition);
            let old = s1.aspace(partition);
            let a = if large {
                Map::new(
                    old.dom(),
                    |x: Gfn|
                        if memory::in_page(gfn, x) {
                            Mapping { perms, ..old[x] }
                        } else {
                            old[x]
                        },
                )
            } else {
                old.insert(gfn, Mapping { perms, ..old[gfn] })
            };
            lemma_agree_shrunk(s1, s2, p, partition, a);
            assert(t1.domains =~= t2.domains);
            assert(t1.iotlb =~= t2.iotlb);
            lemma_agree_fields(s1.shrunk(partition, a), s2.shrunk(partition, a), p, t1, t2);
        },
        Rep::QueryGpa { .. } => {},
    }
}

/// A run of reps keeps states agreeing.
pub proof fn lemma_t6_reps(
    s1: State,
    s2: State,
    p: PartitionId,
    reps: Seq<Rep>,
    outs: Seq<Output>,
    from: nat,
    to: nat,
)
    requires
        inv(s1),
        p != ROOT,
        agree(s1, s2, p),
        rep::reps_succeed(s1, reps, outs, from, to),
    ensures
        agree(
            rep::after_reps(s1, reps, outs, from, to),
            rep::after_reps(s2, reps, outs, from, to),
            p,
        ),
    decreases to - from,
{
    if from < to {
        let (r, out) = (reps[from as int], outs[0]);
        lemma_t6_rep(s1, s2, p, r, out);
        rep::proofs::lemma_rep(s1, r, out);
        let (x1, x2) = (rep::rep_effect(s1, r, out), rep::rep_effect(s2, r, out));
        lemma_t6_reps(x1, x2, p, reps, outs.drop_first(), from + 1, to);
    }
}

/// T6 for hypercalls: the root VP that calls is outside every child.
pub proof fn lemma_t6_hypercall(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    call: Hypercall,
    outcome: Outcome,
    len: nat,
    t1: State,
    t2: State,
)
    requires
        inv(s1),
        p != ROOT,
        agree(s1, s2, p),
        hypercall(s1, t1, cpu, call, outcome, len),
        hypercall(s2, t2, cpu, call, outcome, len),
    ensures
        agree(t1, t2, p),
{
    match call {
        Hypercall::Simple { call } => if outcome.status == Some(Status::Success) {
            let out = outcome.out[0];
            // The calling CPU runs its root VP.
            crate::state::proofs::lemma_running(s1, cpu);
            lemma_t6_effect(s1, s2, p, cpu, call, out, len);
            if !(call is DispatchVp) {
                crate::hypercall::proofs::lemma_effect(s1, cpu, call, out, len);
                let (x1, x2) = (effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len));
                lemma_t6_returned(x1, x2, p, cpu, outcome, len);
            }
        } else {
            lemma_t6_returned(s1, s2, p, cpu, outcome, len);
        },
        Hypercall::Rep { reps, start } => {
            let (end, outs) = (outcome.reps, outcome.out);
            lemma_t6_reps(s1, s2, p, reps, outs, start, end);
            rep::proofs::lemma_reps(s1, reps, outs, start, end);
            let (x1, x2) = (
                rep::after_reps(s1, reps, outs, start, end),
                rep::after_reps(s2, reps, outs, start, end),
            );
            lemma_t6_returned(x1, x2, p, cpu, outcome, len);
        },
        Hypercall::Malformed { .. } => lemma_t6_returned(s1, s2, p, cpu, outcome, len),
    }
}

} // verus!
