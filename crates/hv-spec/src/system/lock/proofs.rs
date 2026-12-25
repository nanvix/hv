// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Every step that doesn't need hv's partition-table lock keeps what the lock guards
//! (`lemma_step_alike`), and so does every run of them (`lemma_runs_alike`). `calls` has the steps
//! that need it.
use vstd::prelude::*;

use super::*;
use crate::env;
use crate::exit::proofs::{lemma_fast_call_shape, lemma_flush_done_shape};
use crate::exit::{ExitInfo, exit, flush};
use crate::hypercall::interrupt::delivered;
use crate::hypercall::rep::after_reps;
use crate::hypercall::vp::{init_applied, sipi_applied};
use crate::hypercall::{Outcome, Output, Rep, effect, valid};
use crate::invariant::*;
use crate::state::proofs::lemma_running;
use crate::system::proofs::lemma_next;

pub mod allowed;
pub mod calls;

verus! {

/// States that are alike a third one are alike.
pub proof fn lemma_alike_trans(s: State, t: State, u: State)
    requires
        guarded_alike(s, t),
        guarded_alike(t, u),
    ensures
        guarded_alike(s, u),
{
    assert forall|p: PartitionId| #[trigger] s.partitions.contains_key(p) implies partition_alike(
        p,
        s.partitions[p],
        u.partitions[p],
    ) by {
        assert(partition_alike(p, s.partitions[p], t.partitions[p]));
        assert(partition_alike(p, t.partitions[p], u.partitions[p]));
        assert forall|i: VpIndex|
            #![trigger u.partitions[p].vps[i]]
            u.partitions[p].vps.contains_key(i) implies vp_alike(
            s.partitions[p].vps[i],
            u.partitions[p].vps[i],
        ) by {
            assert(vp_alike(t.partitions[p].vps[i], u.partitions[p].vps[i]));
            assert(vp_alike(s.partitions[p].vps[i], t.partitions[p].vps[i]));
        }
    }
}

/// Runs that lag reverse, as T7's do.
pub proof fn lemma_runs_lag(view: State, actual: State, cpu: CpuId)
    requires
        runs_lag(view, actual, cpu),
    ensures
        runs_settle(actual, view, cpu),
{
    env::proofs::reverse::lemma_runs_lag(view, actual, cpu);
}

/// Changing VP `v` in what `vp_alike` leaves out keeps what the lock guards, unless `v`'s partition
/// is a child in setup.
pub proof fn lemma_vp_alike(s: State, v: VpRef, x: Vp)
    requires
        s.has_vp(v),
        vp_alike(s.vp(v), x),
        !in_setup(s, v.partition),
    ensures
        guarded_alike(s, s.with_vp(v, x)),
{
    let t = s.with_vp(v, x);
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.partitions[v.partition].vps.dom() =~= s.partitions[v.partition].vps.dom());
}

/// An exit keeps what the lock guards, but for the pages' MSRs of the partition whose VP exits.
/// Only a write of them changes them, and that one needs the lock.
#[verifier::spinoff_prover]
pub proof fn lemma_exit_alike(s: State, t: State, c: CpuId, x: Exit, info: ExitInfo)
    requires
        inv(s),
        exit(s, t, c, x, info),
    ensures
        ({
            let p = s.running(c).partition;
            let page = t.partitions[p].hypercall_page;
            &&& guarded_alike(
                s.with_partition(p, Partition { hypercall_page: page, ..s.partitions[p] }),
                t,
            )
            &&& needs_lock(s, Step::Exit { cpu: c, exit: x, info }) || page
                == s.partitions[p].hypercall_page
        }),
{
    let v = s.running(c);
    lemma_running(s, c);
    match x {
        Exit::FastCall { input } => {
            lemma_fast_call_shape(s, v, flush::child_call(s.vp(v).regs, input), info);
        },
        Exit::FlushDone => lemma_flush_done_shape(s, v, info),
        _ => {},
    }
    let page = t.partitions[v.partition].hypercall_page;
    let u = s.with_partition(
        v.partition,
        Partition { hypercall_page: page, ..s.partitions[v.partition] },
    );
    assert(t.cpus.dom() =~= u.cpus.dom());
    assert(t.partitions.dom() =~= u.partitions.dom());
    assert(t.partitions[v.partition].vps.dom() =~= u.partitions[v.partition].vps.dom());
    assert(t.partitions[ROOT].vps.dom() =~= u.partitions[ROOT].vps.dom());
}

/// An exit that doesn't need the lock keeps what it guards.
#[verifier::spinoff_prover]
proof fn lemma_exit_step_alike(s: State, t: State, c: CpuId, x: Exit, info: ExitInfo)
    requires
        inv(s),
        next(s, t, Step::Exit { cpu: c, exit: x, info }),
        !needs_lock(s, Step::Exit { cpu: c, exit: x, info }),
    ensures
        guarded_alike(s, t),
{
    let p = s.running(c).partition;
    lemma_running(s, c);
    lemma_exit_alike(s, t, c, x, info);
    assert(s.with_partition(p, s.partitions[p]).partitions =~= s.partitions);
}

/// DispatchVp keeps what the lock guards. It changes the VP that it dispatches, that partition's
/// marks and flushes, the root VP that calls, and the CPU.
#[verifier::spinoff_prover]
proof fn lemma_dispatch_alike(s: State, c: CpuId, call: Call, out: Output, len: nat)
    requires
        inv(s),
        s.cpus.contains_key(c),
        valid(s, call),
        call is DispatchVp,
    ensures
        guarded_alike(s, effect(s, c, call, out, len)),
{
    let t = effect(s, c, call, out, len);
    if let Call::DispatchVp { vp, .. } = call {
        reveal(init_applied);
        reveal(sipi_applied);
        assert(t.cpus.dom() =~= s.cpus.dom());
        assert(t.partitions.dom() =~= s.partitions.dom());
        assert(t.partitions[vp.partition].vps.dom() =~= s.partitions[vp.partition].vps.dom());
        assert(t.partitions[ROOT].vps.dom() =~= s.partitions[ROOT].vps.dom());
    }
}

/// Reps that only query leave the state as it is.
proof fn lemma_queries(s: State, reps: Seq<Rep>, outs: Seq<Output>, from: nat, to: nat)
    requires
        forall|i: int| from <= i < to ==> #[trigger] reps[i] is QueryGpa,
    ensures
        after_reps(s, reps, outs, from, to) == s,
    decreases to - from,
{
    if from < to {
        assert(reps[from as int] is QueryGpa);
        lemma_queries(s, reps, outs.drop_first(), from + 1, to);
    }
}

/// A valid call that doesn't need the lock, other than DispatchVp, keeps what it guards: it only
/// reads, or it asserts an interrupt at a finalized child's VPs.
#[verifier::spinoff_prover]
proof fn lemma_effect_alike(s: State, c: CpuId, call: Call, out: Output, len: nat)
    requires
        s.has_vp(VpRef { partition: ROOT, index: c }),
        valid(s, call),
        !call_needs_lock(s, call),
        !(call is DispatchVp),
    ensures
        guarded_alike(s, effect(s, c, call, out, len)),
        effect(s, c, call, out, len).has_vp(VpRef { partition: ROOT, index: c }),
{
    let t = effect(s, c, call, out, len);
    match call {
        Call::AssertInterrupt { vp, .. } => lemma_vp_alike(s, vp, t.vp(vp)),
        Call::AssertVirtualInterrupt { partition: p, .. } => {
            reveal(delivered);
            assert(t.partitions.dom() =~= s.partitions.dom());
            assert(t.partitions[p].vps.dom() =~= s.partitions[p].vps.dom());
        },
        _ => {},
    }
}

/// A VMCALL that doesn't need the lock keeps what it guards: one that fails, that only reads or
/// queries, or that asserts an interrupt at a finalized child, and DispatchVp.
#[verifier::spinoff_prover]
proof fn lemma_hypercall_alike(
    s: State,
    t: State,
    c: CpuId,
    call: Hypercall,
    outcome: Outcome,
    len: nat,
)
    requires
        inv(s),
        next(s, t, Step::Hypercall { cpu: c, call, outcome, len }),
        !needs_lock(s, Step::Hypercall { cpu: c, call, outcome, len }),
    ensures
        guarded_alike(s, t),
{
    lemma_running(s, c);
    let r = VpRef { partition: ROOT, index: c };
    // The state that hv returns to the root from.
    let mid = match call {
        Hypercall::Simple { call } if outcome.status == Some(Status::Success) => {
            let out = outcome.out[0];
            if call is DispatchVp {
                lemma_dispatch_alike(s, c, call, out, len);
                return;
            }
            lemma_effect_alike(s, c, call, out, len);
            effect(s, c, call, out, len)
        },
        Hypercall::Rep { reps, start } => {
            lemma_queries(s, reps, outcome.out, start, outcome.reps);
            s
        },
        _ => s,
    };
    lemma_vp_alike(mid, r, t.vp(r));
    lemma_alike_trans(s, mid, t);
}

/// The step of a VP that a CPU runs keeps what the lock guards: it changes that VP alone, whose
/// partition is the root or a finalized child.
#[verifier::spinoff_prover]
proof fn lemma_run_alike(s: State, t: State, step: Step)
    requires
        inv(s),
        next(s, t, step),
        step is InterruptReturn || step is Inject || step is Untake || step is Run,
    ensures
        guarded_alike(s, t),
{
    let c = match step {
        Step::InterruptReturn { cpu, .. } => cpu,
        Step::Inject { cpu, .. } => cpu,
        Step::Untake { cpu, .. } => cpu,
        Step::Run { cpu, .. } => cpu,
        _ => arbitrary(),
    };
    lemma_running(s, c);
    lemma_vp_alike(s, s.running(c), t.vp(s.running(c)));
}

/// An event for a VP keeps what the lock guards, unless the VP is one of a child in setup: it
/// changes that VP alone.
#[verifier::spinoff_prover]
proof fn lemma_event_alike(s: State, t: State, step: Step)
    requires
        inv(s),
        next(s, t, step),
        !needs_lock(s, step),
        step is InterruptVisit || step is Ipi || step is Expire || step is DeviceInterrupt
            || step is PlatformNmi,
    ensures
        guarded_alike(s, t),
{
    let v = match step {
        Step::InterruptVisit { vp, .. } => vp,
        Step::Ipi { cpu, target, .. } => {
            lemma_running(s, cpu);
            target
        },
        Step::Expire { vp, .. } => vp,
        Step::DeviceInterrupt { route } => route.target,
        Step::PlatformNmi { cpu } => VpRef { partition: ROOT, index: cpu },
        _ => arbitrary(),
    };
    assert(s.has_vp(v));
    lemma_vp_alike(s, v, t.vp(v));
}

/// What the CPUs and the IOMMUs cache isn't the lock's, nor is a CPU's flush.
#[verifier::spinoff_prover]
proof fn lemma_cache_alike(s: State, t: State, step: Step)
    requires
        next(s, t, step),
        step is TlbFill || step is TlbEvict || step is Flush || step is IotlbFill
            || step is IotlbEvict,
    ensures
        guarded_alike(s, t),
{
    assert(t.cpus.dom() =~= s.cpus.dom());
}

/// Every step that doesn't need the lock keeps what it guards.
pub proof fn lemma_step_alike(s: State, t: State, step: Step)
    requires
        inv(s),
        next(s, t, step),
        !needs_lock(s, step),
    ensures
        guarded_alike(s, t),
{
    hide(inv);
    hide(next);
    hide(guarded_alike);
    match step {
        Step::Hypercall { cpu: c, call, outcome, len } => {
            lemma_hypercall_alike(s, t, c, call, outcome, len);
        },
        Step::Exit { cpu: c, exit: x, info } => lemma_exit_step_alike(s, t, c, x, info),
        Step::InterruptReturn { .. }
        | Step::Inject { .. }
        | Step::Untake { .. }
        | Step::Run { .. } => lemma_run_alike(s, t, step),
        Step::InterruptVisit { .. }
        | Step::Ipi { .. }
        | Step::Expire { .. }
        | Step::DeviceInterrupt { .. }
        | Step::PlatformNmi { .. } => lemma_event_alike(s, t, step),
        Step::TlbFill { .. }
        | Step::TlbEvict { .. }
        | Step::Flush { .. }
        | Step::IotlbFill { .. }
        | Step::IotlbEvict { .. } => lemma_cache_alike(s, t, step),
        Step::PoolTake { .. } | Step::PoolRelease { .. } | Step::Invalidate { .. } => {},
    }
}

/// So does every run of them, and it keeps the invariant.
pub proof fn lemma_runs_alike(s: State, steps: Seq<Step>, t: State)
    requires
        inv(s),
        runs_unlocked(s, steps, t),
    ensures
        guarded_alike(s, t),
        inv(t),
    decreases steps.len(),
{
    if steps.len() > 0 {
        let mid = choose|mid: State| #[trigger]
            next(s, mid, steps[0]) && !needs_lock(s, steps[0]) && runs_unlocked(
                mid,
                steps.drop_first(),
                t,
            );
        lemma_step_alike(s, mid, steps[0]);
        lemma_next(s, mid, steps[0]);
        lemma_runs_alike(mid, steps.drop_first(), t);
        lemma_alike_trans(s, mid, t);
    }
}

} // verus!
