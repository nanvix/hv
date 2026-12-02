// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;
use crate::invariant::*;

verus! {

/// A rep that succeeds preserves the invariant, the partitions, and the CPUs.
pub proof fn lemma_rep(s: State, r: Rep, out: Output)
    requires
        inv(s),
        rep_ok(s, r, out),
    ensures
        inv(rep_effect(s, r, out)),
        rep_effect(s, r, out).partitions.dom() == s.partitions.dom(),
        rep_effect(s, r, out).cpus.dom() == s.cpus.dom(),
{
    match r {
        Rep::Deposit { frame } => memory::proofs::lemma_deposit(s, frame),
        Rep::Withdraw => memory::proofs::lemma_withdraw(s, out->frame),
        Rep::MapGpa { partition, gfn, frame, perms, large } => if large {
            memory::proofs::lemma_map_large(s, partition, gfn, frame, perms);
        } else {
            memory::proofs::lemma_map(s, partition, gfn, frame, perms);
        },
        Rep::UnmapGpa { partition, gfn, large } => {
            if large {
                if memory::maps_any(s, partition, gfn) {
                    memory::proofs::lemma_unmap_large(s, partition, gfn);
                }
            } else if memory::unmap_valid(s, partition, gfn) {
                memory::proofs::lemma_unmap(s, partition, gfn);
            }
        },
        Rep::ProtectGpa { partition, gfn, perms, large } => if large {
            memory::proofs::lemma_protect_large(s, partition, gfn, perms);
        } else {
            memory::proofs::lemma_protect(s, partition, gfn, perms);
        },
        Rep::QueryGpa { partition: _, gfn: _ } => {},
    }
    assert(rep_effect(s, r, out).partitions.dom() =~= s.partitions.dom());
    assert(rep_effect(s, r, out).cpus.dom() =~= s.cpus.dom());
}

/// Every run of reps that succeed preserves the invariant, the partitions, and the CPUs, so hv
/// may stop a rep call after any rep.
pub proof fn lemma_reps(s: State, reps: Seq<Rep>, outs: Seq<Output>, from: nat, to: nat)
    requires
        inv(s),
        reps_succeed(s, reps, outs, from, to),
    ensures
        inv(after_reps(s, reps, outs, from, to)),
        after_reps(s, reps, outs, from, to).partitions.dom() == s.partitions.dom(),
        after_reps(s, reps, outs, from, to).cpus.dom() == s.cpus.dom(),
    decreases to - from,
{
    if from < to {
        lemma_rep(s, reps[from as int], outs[0]);
        lemma_reps(
            rep_effect(s, reps[from as int], outs[0]),
            reps,
            outs.drop_first(),
            from + 1,
            to,
        );
    }
}

/// Stopping a rep call and re-executing it from where it stopped is running it in one go: hv
/// keeps no state between the executions, so reps `from` to `mid` with outputs `first`, and then
/// reps `mid` to `to` with outputs `second`, succeed and end in the same state as reps `from` to
/// `to` with outputs `first + second`.
pub proof fn lemma_reps_split(
    s: State,
    reps: Seq<Rep>,
    first: Seq<Output>,
    second: Seq<Output>,
    from: nat,
    mid: nat,
    to: nat,
)
    requires
        from <= mid <= to,
        first.len() == mid - from,
    ensures
        reps_succeed(s, reps, first + second, from, to) == (reps_succeed(s, reps, first, from, mid)
            && reps_succeed(after_reps(s, reps, first, from, mid), reps, second, mid, to)),
        after_reps(s, reps, first + second, from, to) == after_reps(
            after_reps(s, reps, first, from, mid),
            reps,
            second,
            mid,
            to,
        ),
    decreases mid - from,
{
    if from < mid {
        assert((first + second)[0] == first[0]);
        assert((first + second).drop_first() =~= first.drop_first() + second);
        lemma_reps_split(
            rep_effect(s, reps[from as int], first[0]),
            reps,
            first.drop_first(),
            second,
            from + 1,
            mid,
            to,
        );
    } else {
        assert(first + second =~= second);
    }
}

} // verus!
