// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A call of the lock's holder, on two states that are alike in what the lock guards
//! (`guarded_alike`): the holder's own view, which T7 is about, and the machine's, in which the
//! other CPUs run children's VPs. The same call with the same outcome leaves them alike
//! (`lemma_call_alike`). What a call reads to decide its effect is what the lock guards, or the
//! state of a VP that it then sets, as a dispatch can. `lemma_vmcall_alike` is about a whole
//! VMCALL, as T7 has it. The two other holds that change what the lock guards are the root's MTRR
//! write (`lemma_invalidate_alike`) and a child's write of its pages' MSRs (`lemma_page_alike`).
use vstd::prelude::*;

use super::*;
use crate::env::proofs::lemma_pool_moves_inv;
use crate::env::{invalidate, pool_moves};
use crate::hypercall::interrupt::delivered;
use crate::hypercall::proofs::lemma_hypercall;
use crate::hypercall::rep::{after_reps, rep_effect, rep_ok, reps_succeed};
use crate::hypercall::{Rep, hypercall, output, returned};

verus! {

/// States that are alike are so both ways.
pub proof fn lemma_alike_sym(s: State, t: State)
    requires
        guarded_alike(s, t),
    ensures
        guarded_alike(t, s),
{
    assert forall|p: PartitionId| #[trigger] t.partitions.contains_key(p) implies partition_alike(
        p,
        t.partitions[p],
        s.partitions[p],
    ) by {
        assert(partition_alike(p, s.partitions[p], t.partitions[p]));
        assert forall|i: VpIndex|
            #![trigger s.partitions[p].vps[i]]
            s.partitions[p].vps.contains_key(i) implies vp_alike(
            t.partitions[p].vps[i],
            s.partitions[p].vps[i],
        ) by {
            assert(vp_alike(s.partitions[p].vps[i], t.partitions[p].vps[i]));
        }
    }
}

/// The other CPUs' runs while a CPU holds the lock keep what it guards.
pub proof fn lemma_settle_alike(view: State, actual: State, cpu: CpuId)
    requires
        runs_settle(view, actual, cpu),
    ensures
        guarded_alike(view, actual),
{
}

/// A rep keeps states alike. Reps change the partitions' memory, never the root's VPs.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_rep_alike(s: State, t: State, r: Rep, out: Output)
    requires
        guarded_alike(s, t),
        s.partitions.contains_key(ROOT),
        rep_ok(s, r, out),
    ensures
        guarded_alike(rep_effect(s, r, out), rep_effect(t, r, out)),
        rep_effect(s, r, out).partitions.contains_key(ROOT),
        rep_effect(s, r, out).partitions[ROOT].vps == s.partitions[ROOT].vps,
{
    let (a, b) = (rep_effect(s, r, out), rep_effect(t, r, out));
    let p = match r {
        Rep::Deposit { .. } | Rep::Withdraw => ROOT,
        Rep::MapGpa { partition, .. } => partition,
        Rep::UnmapGpa { partition, .. } => partition,
        Rep::ProtectGpa { partition, .. } => partition,
        Rep::QueryGpa { partition, .. } => partition,
    };
    assert(s.partitions.contains_key(p));
    assert(s.aspace(p) == t.aspace(p));
    assert(a.partitions.dom() =~= b.partitions.dom());
    assert(a.cpus.dom() =~= b.cpus.dom());
    assert(a.frames =~= b.frames);
    assert(a.domains =~= b.domains);
    assert(a.partitions[p].aspace =~= b.partitions[p].aspace);
    assert(a.partitions[p].large =~= b.partitions[p].large);
}

/// So does every run of reps.
pub(super) proof fn lemma_reps_alike(
    s: State,
    t: State,
    reps: Seq<Rep>,
    outs: Seq<Output>,
    from: nat,
    to: nat,
)
    requires
        guarded_alike(s, t),
        s.partitions.contains_key(ROOT),
        reps_succeed(s, reps, outs, from, to),
    ensures
        guarded_alike(after_reps(s, reps, outs, from, to), after_reps(t, reps, outs, from, to)),
        after_reps(s, reps, outs, from, to).partitions.contains_key(ROOT),
        after_reps(s, reps, outs, from, to).partitions[ROOT].vps == s.partitions[ROOT].vps,
    decreases to - from,
{
    if from < to {
        let r = reps[from as int];
        lemma_rep_alike(s, t, r, outs[0]);
        lemma_reps_alike(
            rep_effect(s, r, outs[0]),
            rep_effect(t, r, outs[0]),
            reps,
            outs.drop_first(),
            from + 1,
            to,
        );
    }
}

/// A call on a partition keeps states alike, and the root's VP `cpu`.
#[verifier::spinoff_prover]
proof fn lemma_partition_call_alike(
    s: State,
    t: State,
    cpu: CpuId,
    call: Call,
    out: Output,
    len: nat,
)
    requires
        guarded_alike(s, t),
        s.has_vp(VpRef { partition: ROOT, index: cpu }),
        valid(s, call),
        output(s, call, out),
        call is CreatePartition || call is DeletePartition || call is SetProperty
            || call is SetMsrPolicy || call is SetHypercallPolicy || call is FinalizePartition,
    ensures
        guarded_alike(effect(s, cpu, call, out, len), effect(t, cpu, call, out, len)),
        effect(s, cpu, call, out, len).has_vp(VpRef { partition: ROOT, index: cpu }),
{
    let (a, b) = (effect(s, cpu, call, out, len), effect(t, cpu, call, out, len));
    assert(a.partitions.dom() =~= b.partitions.dom());
    assert(a.cpus.dom() =~= b.cpus.dom());
}

/// CreateVp and DeleteVp keep states alike, and the root's VP `cpu`.
#[verifier::spinoff_prover]
proof fn lemma_vps_call_alike(s: State, t: State, cpu: CpuId, call: Call, out: Output, len: nat)
    requires
        guarded_alike(s, t),
        s.has_vp(VpRef { partition: ROOT, index: cpu }),
        valid(s, call),
        call is CreateVp || call is DeleteVp,
    ensures
        guarded_alike(effect(s, cpu, call, out, len), effect(t, cpu, call, out, len)),
        effect(s, cpu, call, out, len).has_vp(VpRef { partition: ROOT, index: cpu }),
{
    let (a, b) = (effect(s, cpu, call, out, len), effect(t, cpu, call, out, len));
    let p = match call {
        Call::CreateVp { vp, .. } => vp.partition,
        Call::DeleteVp { vp } => vp.partition,
        _ => arbitrary(),
    };
    assert(s.partitions.contains_key(p));
    assert(a.partitions.dom() =~= b.partitions.dom());
    assert(a.partitions[p].vps.dom() =~= b.partitions[p].vps.dom());
}

/// A call that sets a VP's state or its CPUID table, or that asserts an interrupt at it, keeps
/// states alike, and the root's VP `cpu`: it sets the VP's registers, activity and events, as a
/// dispatch could, and its CPUID table only in setup, where the states have the same VPs.
#[verifier::spinoff_prover]
proof fn lemma_vp_call_alike(s: State, t: State, cpu: CpuId, call: Call, out: Output, len: nat)
    requires
        guarded_alike(s, t),
        s.has_vp(VpRef { partition: ROOT, index: cpu }),
        valid(s, call),
        call is SetVpState || call is SetVpCpuid || call is AssertInterrupt,
    ensures
        guarded_alike(effect(s, cpu, call, out, len), effect(t, cpu, call, out, len)),
        effect(s, cpu, call, out, len).has_vp(VpRef { partition: ROOT, index: cpu }),
{
    let (a, b) = (effect(s, cpu, call, out, len), effect(t, cpu, call, out, len));
    let v = match call {
        Call::SetVpState { vp, .. } => vp,
        Call::SetVpCpuid { vp, .. } => vp,
        Call::AssertInterrupt { vp, .. } => vp,
        _ => arbitrary(),
    };
    assert(s.has_vp(v));
    assert(vp_alike(s.vp(v), t.vp(v)));
    assert(a.partitions.dom() =~= b.partitions.dom());
    assert(a.partitions[v.partition].vps.dom() =~= b.partitions[v.partition].vps.dom());
}

/// AssertVirtualInterrupt on a child in setup keeps states alike, and the root's VP `cpu`: both
/// states have the same VPs there.
#[verifier::spinoff_prover]
proof fn lemma_delivered_alike(s: State, t: State, cpu: CpuId, call: Call, out: Output, len: nat)
    requires
        guarded_alike(s, t),
        s.has_vp(VpRef { partition: ROOT, index: cpu }),
        valid(s, call),
        output(s, call, out),
        call is AssertVirtualInterrupt,
    ensures
        guarded_alike(effect(s, cpu, call, out, len), effect(t, cpu, call, out, len)),
        effect(s, cpu, call, out, len).has_vp(VpRef { partition: ROOT, index: cpu }),
{
    let (a, b) = (effect(s, cpu, call, out, len), effect(t, cpu, call, out, len));
    if let Call::AssertVirtualInterrupt { partition: p, .. } = call {
        reveal(delivered);
        assert(s.partitions.contains_key(p));
        assert(s.partitions[p].phase is Setup);
        assert(t.partitions[p].vps == s.partitions[p].vps);
        assert(a.partitions.dom() =~= b.partitions.dom());
        assert(a.partitions[p].vps =~= b.partitions[p].vps);
    }
}

/// The call's return to the root VP keeps states alike.
proof fn lemma_returned_alike(s: State, t: State, cpu: CpuId, outcome: Outcome, len: nat)
    requires
        guarded_alike(s, t),
        s.has_vp(VpRef { partition: ROOT, index: cpu }),
    ensures
        guarded_alike(returned(s, cpu, outcome, len), returned(t, cpu, outcome, len)),
{
    let (a, b) = (returned(s, cpu, outcome, len), returned(t, cpu, outcome, len));
    assert(a.partitions.dom() =~= b.partitions.dom());
    assert(a.partitions[ROOT].vps.dom() =~= b.partitions[ROOT].vps.dom());
    assert(vp_alike(s.partitions[ROOT].vps[cpu], t.partitions[ROOT].vps[cpu]));
}

/// The same call with the same outcome, from two states that are alike, ends in two that are.
pub proof fn lemma_call_alike(
    s: State,
    s2: State,
    t: State,
    t2: State,
    cpu: CpuId,
    call: Hypercall,
    outcome: Outcome,
    len: nat,
)
    requires
        inv(s),
        inv(t),
        guarded_alike(s, t),
        hypercall(s, s2, cpu, call, outcome, len),
        hypercall(t, t2, cpu, call, outcome, len),
    ensures
        guarded_alike(s2, t2),
{
    lemma_running(s, cpu);
    lemma_running(t, cpu);
    let r = VpRef { partition: ROOT, index: cpu };
    assert(s.has_vp(r));
    match call {
        Hypercall::Simple { call } => {
            if outcome.status == Some(Status::Success) {
                let out = outcome.out[0];
                let (a, b) = (effect(s, cpu, call, out, len), effect(t, cpu, call, out, len));
                match call {
                    Call::DispatchVp { .. } => {
                        lemma_dispatch_alike(s, cpu, call, out, len);
                        lemma_dispatch_alike(t, cpu, call, out, len);
                        lemma_alike_sym(s, a);
                        lemma_alike_trans(a, s, t);
                        lemma_alike_trans(a, t, b);
                    },
                    Call::CreatePartition { .. }
                    | Call::DeletePartition { .. }
                    | Call::SetProperty { .. }
                    | Call::SetMsrPolicy { .. }
                    | Call::SetHypercallPolicy { .. }
                    | Call::FinalizePartition { .. } => {
                        lemma_partition_call_alike(s, t, cpu, call, out, len);
                    },
                    Call::CreateVp { .. } | Call::DeleteVp { .. } => {
                        lemma_vps_call_alike(s, t, cpu, call, out, len);
                    },
                    Call::SetVpState { .. }
                    | Call::SetVpCpuid { .. }
                    | Call::AssertInterrupt { .. } => {
                        lemma_vp_call_alike(s, t, cpu, call, out, len);
                    },
                    Call::AssertVirtualInterrupt { .. } => {
                        lemma_delivered_alike(s, t, cpu, call, out, len);
                    },
                    _ => {},
                }
                if !(call is DispatchVp) {
                    lemma_returned_alike(a, b, cpu, outcome, len);
                }
            } else {
                lemma_returned_alike(s, t, cpu, outcome, len);
            }
        },
        Hypercall::Rep { reps, start } => {
            let (out, end) = (outcome.out, outcome.reps);
            lemma_reps_alike(s, t, reps, out, start, end);
            lemma_returned_alike(
                after_reps(s, reps, out, start, end),
                after_reps(t, reps, out, start, end),
                cpu,
                outcome,
                len,
            );
        },
        Hypercall::Malformed { .. } => lemma_returned_alike(s, t, cpu, outcome, len),
    }
}

/// A VMCALL under the lock leaves the machine's state alike the holder's, if it found it so. T7
/// (`theorems::t7_hypercall_correctness`) has the holder's account, from `view` to `post`: the
/// other CPUs' runs to `lin`, the call's step to `mid`, its pool moves to `after`, and the other
/// CPUs' runs again, which keep the children's pages (`runs_settle`). The machine goes from
/// its own state `s` to `t`, and then makes the same pool moves:
/// - Where the call changes what the lock guards (`needs_lock`), the machine takes the same call
///   with the same outcome.
/// - Otherwise, steps that need no lock lead to `t`. A call that hv refuses may even be one that
///   hv-spec allows in `s`. hv refuses a call on a VP once a dispatch has marked the VP's slot as
///   running (hv-vp's `Slot::run`). In the machine's state, the VP is idle until the dispatch
///   enters it, and stays idle where it's a stage B VP that sleeps, which the dispatch never enters
///   (`vp::halt_now`). For such a call, the machine takes only hv's return to the root VP, which is
///   a run of that VP.
pub proof fn lemma_vmcall_alike(
    view: State,
    lin: State,
    mid: State,
    after: State,
    post: State,
    s: State,
    t: State,
    cpu: CpuId,
    call: Hypercall,
    outcome: Outcome,
    len: nat,
)
    requires
        inv(s),
        guarded_alike(view, s),
        runs_settle(view, lin, cpu),
        hypercall(lin, mid, cpu, call, outcome, len),
        pool_moves(mid, after),
        runs_settle(after, post, cpu),
        if needs_lock(lin, Step::Hypercall { cpu, call, outcome, len }) {
            hypercall(s, t, cpu, call, outcome, len)
        } else {
            guarded_alike(s, t) && inv(t)
        },
    ensures
        pool_moves(t, State { frames: after.frames, ..t }),
        guarded_alike(post, State { frames: after.frames, ..t }),
        inv(State { frames: after.frames, ..t }),
{
    let u = State { frames: after.frames, ..t };
    lemma_settle_alike(view, lin, cpu);
    lemma_alike_sym(view, lin);
    lemma_alike_trans(lin, view, s);
    let step = Step::Hypercall { cpu, call, outcome, len };
    if needs_lock(lin, step) {
        lemma_call_alike(lin, mid, s, t, cpu, call, outcome, len);
        lemma_hypercall(s, t, cpu, call, outcome, len);
    } else {
        lemma_step_alike(lin, mid, step);
        lemma_alike_sym(lin, mid);
        lemma_alike_trans(mid, lin, s);
        lemma_alike_trans(mid, s, t);
    }
    assert(pool_moves(t, u));
    lemma_pool_moves_inv(t, u);
    assert(guarded_alike(after, u)) by {
        assert forall|p: PartitionId| #[trigger]
            after.partitions.contains_key(p) implies partition_alike(
            p,
            after.partitions[p],
            u.partitions[p],
        ) by {
            assert(partition_alike(p, mid.partitions[p], t.partitions[p]));
        }
    }
    lemma_settle_alike(after, post, cpu);
    lemma_alike_sym(after, post);
    lemma_alike_trans(post, after, u);
}

/// The invalidation of a partition keeps states alike. The root's MTRR write takes two of the
/// root's.
pub proof fn lemma_invalidate_alike(s: State, s2: State, t: State, t2: State, p: PartitionId)
    requires
        guarded_alike(s, t),
        invalidate(s, s2, p),
        invalidate(t, t2, p),
    ensures
        guarded_alike(s2, t2),
{
    assert(s2.partitions.dom() =~= t2.partitions.dom());
    assert(s2.cpus.dom() =~= t2.cpus.dom());
}

/// A child's write of its pages' MSRs, which hv takes under the lock, leaves the machine's state
/// alike the holder's, with the page that the machine's exit sets.
pub proof fn lemma_page_alike(view: State, s: State, t: State, c: CpuId, x: Exit, info: ExitInfo)
    requires
        inv(s),
        guarded_alike(view, s),
        exit(s, t, c, x, info),
    ensures
        ({
            let p = s.running(c).partition;
            let page = t.partitions[p].hypercall_page;
            guarded_alike(
                view.with_partition(p, Partition { hypercall_page: page, ..view.partitions[p] }),
                t,
            )
        }),
{
    let p = s.running(c).partition;
    let page = t.partitions[p].hypercall_page;
    let v = view.with_partition(p, Partition { hypercall_page: page, ..view.partitions[p] });
    let u = s.with_partition(p, Partition { hypercall_page: page, ..s.partitions[p] });
    lemma_running(s, c);
    lemma_exit_alike(s, t, c, x, info);
    assert(partition_alike(p, view.partitions[p], s.partitions[p]));
    assert(v.partitions.dom() =~= u.partitions.dom());
    assert(guarded_alike(v, u));
    lemma_alike_trans(v, u, t);
}

} // verus!
