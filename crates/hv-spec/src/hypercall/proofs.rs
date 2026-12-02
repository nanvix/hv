// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;
use crate::invariant::*;
use crate::state::proofs::*;

verus! {

/// Resuming the root VP from its VMCALL preserves the invariant and the partitions.
proof fn lemma_returned(s: State, cpu: CpuId, outcome: Outcome)
    requires
        inv(s),
        s.cpus.contains_key(cpu),
    ensures
        inv(returned(s, cpu, outcome)),
        returned(s, cpu, outcome).partitions.dom() == s.partitions.dom(),
{
    let r = VpRef { partition: ROOT, index: cpu };
    lemma_vp_update(s, r, Vp { regs: vmcall_return(s.vp(r).regs, outcome), ..s.vp(r) });
    assert(returned(s, cpu, outcome).partitions.dom() =~= s.partitions.dom());
}

/// The effect of a valid simple call preserves the invariant.
proof fn lemma_effect(s: State, cpu: CpuId, call: Call, out: Output)
    requires
        inv(s),
        s.cpus.contains_key(cpu),
        s.cpus[cpu].mode is Root,
        valid(s, call),
        output(s, call, out),
    ensures
        inv(effect(s, cpu, call, out)),
        effect(s, cpu, call, out).cpus.dom() == s.cpus.dom(),
{
    match call {
        Call::CreatePartition => partition::proofs::lemma_create(s, out->id),
        Call::DeletePartition { partition } => partition::proofs::lemma_delete(s, partition),
        Call::SetProperty { partition, prop: _, value: _ }
        | Call::SetMsrPolicy { partition, msrs: _ }
        | Call::FinalizePartition { partition } => partition::proofs::lemma_configure(
            s,
            partition,
            effect(s, cpu, call, out).partitions[partition],
        ),
        Call::CreateVp { vp, run_page } => vp::proofs::lemma_create(s, vp, run_page),
        Call::DeleteVp { vp } => vp::proofs::lemma_delete(s, vp),
        Call::DispatchVp { vp, dirty, event } => {
            vp::proofs::lemma_take_inputs(s, vp, dirty, event);
            vp::proofs::lemma_dispatch(vp::take_inputs(s, vp, dirty, event), cpu, vp);
        },
        Call::SetVpState { vp, regs, activity } => vp::proofs::lemma_set_state(
            s,
            vp,
            regs,
            activity,
            out->value,
        ),
        Call::SetVpCpuid { vp, entries } => vp::proofs::lemma_set_cpuid(s, vp, entries),
        Call::AssertInterrupt { vp, vector } => vp::proofs::lemma_assert_interrupt(s, vp, vector),
        _ => {},
    }
    assert(effect(s, cpu, call, out).cpus.dom() =~= s.cpus.dom());
}

/// Every hypercall preserves the invariant, and adds only partitions with unused identifiers.
pub proof fn lemma_hypercall(pre: State, post: State, cpu: CpuId, call: Hypercall, outcome: Outcome)
    requires
        inv(pre),
        hypercall(pre, post, cpu, call, outcome),
    ensures
        inv(post),
        forall|p: PartitionId| #[trigger]
            post.partitions.contains_key(p) && !pre.partitions.contains_key(p)
                ==> partition::unused(pre, p),
{
    match call {
        Hypercall::Simple { call } => {
            if outcome.status == Some(Status::Success) {
                let out = outcome.out[0];
                let mid = effect(pre, cpu, call, out);
                lemma_effect(pre, cpu, call, out);
                if !(call is DispatchVp) {
                    lemma_returned(mid, cpu, outcome);
                }
                if call is CreatePartition {
                    assert(mid.partitions.dom() =~= pre.partitions.dom().insert(out->id));
                } else {
                    assert(mid.partitions.dom() <= pre.partitions.dom());
                }
            } else {
                lemma_returned(pre, cpu, outcome);
            }
        },
        Hypercall::Rep { reps, start } => {
            rep::proofs::lemma_reps(pre, reps, outcome.out, start, outcome.reps);
            lemma_returned(
                rep::after_reps(pre, reps, outcome.out, start, outcome.reps),
                cpu,
                outcome,
            );
        },
        Hypercall::Malformed { start: _, code: _ } => lemma_returned(pre, cpu, outcome),
    }
}

} // verus!
