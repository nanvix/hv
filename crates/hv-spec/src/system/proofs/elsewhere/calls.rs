// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's calls keep a child VP that a CPU runs (`system::stays`). The root VP that calls runs
//! on another CPU, and its call names the VP only to assert an interrupt, which changes the VP's
//! registers and pending events alone (`env::received`). Every other call that may change a VP
//! changes an idle one (`vp::idle_child_vp`), or one of a partition in setup, which runs none
//! (`partition::in_setup`), or a new one. A call that deletes a partition needs it without VPs,
//! and one that creates a partition picks an unused identifier. The reps change only partitions'
//! memory, the frames, the domains, and the caches.
use vstd::prelude::*;

use crate::hypercall::rep::{after_reps, rep_effect};
use crate::hypercall::*;
use crate::invariant::*;
use crate::prim::*;
use crate::state::proofs::lemma_running;
use crate::state::*;
use crate::system::*;

use super::{lemma_keeps_trans, lemma_received_kept, lemma_stays_trans};

verus! {

/// Every rep keeps every VP and every CPU's mode: the ones that invalidate flush the CPUs only.
proof fn lemma_rep_stays(s: State, r: Rep, out: Output, cpu: CpuId)
    requires
        s.cpus.contains_key(cpu),
    ensures
        stays(s, rep_effect(s, r, out), cpu),
        keeps_wait(s, rep_effect(s, r, out), cpu),
{
    let t = rep_effect(s, r, out);
    match r {
        Rep::Deposit { .. } | Rep::UnmapGpa { .. } | Rep::ProtectGpa { .. } => {
            if t != s {
                assert(t.cpus[cpu].mode == s.cpus[cpu].mode);
            }
        },
        _ => {},
    }
}

/// Every run of reps keeps every VP and every CPU's mode.
proof fn lemma_reps_stay(
    s: State,
    reps: Seq<Rep>,
    outs: Seq<Output>,
    from: nat,
    to: nat,
    cpu: CpuId,
)
    requires
        s.cpus.contains_key(cpu),
    ensures
        stays(s, after_reps(s, reps, outs, from, to), cpu),
        keeps_wait(s, after_reps(s, reps, outs, from, to), cpu),
    decreases to - from,
{
    if from < to {
        let next = rep_effect(s, reps[from as int], outs[0]);
        lemma_rep_stays(s, reps[from as int], outs[0], cpu);
        lemma_reps_stay(next, reps, outs.drop_first(), from + 1, to, cpu);
        lemma_stays_trans(s, next, after_reps(s, reps, outs, from, to), cpu);
        lemma_keeps_trans(s, next, after_reps(s, reps, outs, from, to), cpu);
    }
}

/// DispatchVp, by the root VP on CPU `c`, keeps the child VP on `cpu`: it takes another VP, which
/// is idle, and CPU `c`.
#[verifier::spinoff_prover]
proof fn lemma_dispatch_stays(s: State, c: CpuId, call: Call, out: Output, len: nat, cpu: CpuId)
    requires
        inv(s),
        s.cpus.contains_key(cpu),
        s.cpus[cpu].mode is Child,
        c != cpu,
        valid(s, call),
        call is DispatchVp,
    ensures
        stays(s, effect(s, c, call, out, len), cpu),
        keeps_wait(s, effect(s, c, call, out, len), cpu),
{
    lemma_running(s, cpu);
    let t = effect(s, c, call, out, len);
    match call {
        Call::DispatchVp { vp, dirty, event, window, .. } => {
            let taken = vp::take_inputs(s, vp, dirty, event, window);
            let inputs = vp::apply_latches(taken, vp);
            assert(stays(s, inputs, cpu));
            match out {
                Output::Halt { decision } => {
                    if decision is Wake {
                        let woken = inputs.with_vp(
                            vp,
                            Vp { activity: Activity::Active, ..inputs.vp(vp) },
                        );
                        let cleared = crate::exit::flush::fresh(woken, vp);
                        assert(stays(s, cleared, cpu));
                    }
                },
                _ => {
                    let cleared = crate::exit::flush::fresh(inputs, vp);
                    assert(stays(s, cleared, cpu));
                },
            }
        },
        _ => {},
    }
}

/// A call on a partition keeps the child VP on `cpu`: a new partition has an unused identifier, a
/// partition to delete has no VPs, and the others are in setup, while the VP's is finalized.
#[verifier::spinoff_prover]
proof fn lemma_partition_call_stays(
    s: State,
    c: CpuId,
    call: Call,
    out: Output,
    len: nat,
    cpu: CpuId,
)
    requires
        inv(s),
        s.cpus.contains_key(cpu),
        s.cpus[cpu].mode is Child,
        valid(s, call),
        output(s, call, out),
        call is CreatePartition || call is DeletePartition || call is SetProperty
            || call is SetMsrPolicy || call is SetHypercallPolicy || call is FinalizePartition,
    ensures
        stays(s, effect(s, c, call, out, len), cpu),
        keeps_wait(s, effect(s, c, call, out, len), cpu),
{
    lemma_running(s, cpu);
}

/// A call on a VP keeps the child VP on `cpu`: the VP to create is new, the VPs to delete or set
/// are idle, the ones whose CPUID tables change and the receivers of a virtual interrupt that the
/// call delivers itself are in setup, and an asserted interrupt changes the receiver's registers
/// and pending events alone.
#[verifier::spinoff_prover]
proof fn lemma_vp_call_stays(s: State, c: CpuId, call: Call, out: Output, len: nat, cpu: CpuId)
    requires
        inv(s),
        s.cpus.contains_key(cpu),
        s.cpus[cpu].mode is Child,
        valid(s, call),
        output(s, call, out),
        call is CreateVp || call is DeleteVp || call is SetVpState || call is SetVpCpuid
            || call is AssertInterrupt || call is AssertVirtualInterrupt,
    ensures
        stays(s, effect(s, c, call, out, len), cpu),
        keeps_wait(s, effect(s, c, call, out, len), cpu),
{
    lemma_running(s, cpu);
    if let Call::AssertInterrupt { vp, vector, .. } = call {
        let e = Event { source: IrqSource::Vmm, vector };
        lemma_received_kept(s.vp(vp), vp, e, vp::assertion_receipt(out));
    }
}

/// The effect of a valid simple call, by the root VP on CPU `c`, with output `out`, keeps the child
/// VP on `cpu`.
proof fn lemma_effect_stays(s: State, c: CpuId, call: Call, out: Output, len: nat, cpu: CpuId)
    requires
        inv(s),
        s.cpus.contains_key(cpu),
        s.cpus[cpu].mode is Child,
        c != cpu,
        valid(s, call),
        output(s, call, out),
    ensures
        stays(s, effect(s, c, call, out, len), cpu),
        keeps_wait(s, effect(s, c, call, out, len), cpu),
{
    match call {
        Call::DispatchVp { .. } => lemma_dispatch_stays(s, c, call, out, len, cpu),
        Call::CreatePartition { .. }
        | Call::DeletePartition { .. }
        | Call::SetProperty { .. }
        | Call::SetMsrPolicy { .. }
        | Call::SetHypercallPolicy { .. }
        | Call::FinalizePartition { .. } => lemma_partition_call_stays(s, c, call, out, len, cpu),
        Call::CreateVp { .. }
        | Call::DeleteVp { .. }
        | Call::SetVpState { .. }
        | Call::SetVpCpuid { .. }
        | Call::AssertInterrupt { .. }
        | Call::AssertVirtualInterrupt { .. } => lemma_vp_call_stays(s, c, call, out, len, cpu),
        _ => {},
    }
}

/// A call by the root VP on CPU `c` keeps the child VP on `cpu`.
pub proof fn lemma_call_stays(
    s: State,
    t: State,
    c: CpuId,
    call: Hypercall,
    outcome: Outcome,
    len: nat,
    cpu: CpuId,
)
    requires
        inv(s),
        hypercall(s, t, c, call, outcome, len),
        s.cpus.contains_key(cpu),
        s.cpus[cpu].mode is Child,
    ensures
        stays(s, t, cpu),
        keeps_wait(s, t, cpu),
{
    lemma_running(s, cpu);
    match call {
        Hypercall::Simple { call } => {
            if outcome.status == Some(Status::Success) {
                let out = outcome.out[0];
                let e = effect(s, c, call, out, len);
                lemma_effect_stays(s, c, call, out, len, cpu);
                if !(call is DispatchVp) {
                    lemma_stays_trans(s, e, t, cpu);
                    lemma_keeps_trans(s, e, t, cpu);
                }
            }
        },
        Hypercall::Rep { reps, start } => {
            let mid = after_reps(s, reps, outcome.out, start, outcome.reps);
            lemma_reps_stay(s, reps, outcome.out, start, outcome.reps, cpu);
            lemma_stays_trans(s, mid, t, cpu);
            lemma_keeps_trans(s, mid, t, cpu);
        },
        Hypercall::Malformed { .. } => {},
    }
}

} // verus!
