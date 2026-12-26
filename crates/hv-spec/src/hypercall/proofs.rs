// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;
use crate::env::pool_moves;
use crate::invariant::*;
use crate::state::proofs::*;

verus! {

/// Resuming the root VP from its VMCALL preserves the invariant and the partitions.
pub(crate) proof fn lemma_returned(s: State, cpu: CpuId, outcome: Outcome, len: nat)
    requires
        inv(s),
        s.cpus.contains_key(cpu),
    ensures
        inv(returned(s, cpu, outcome, len)),
        returned(s, cpu, outcome, len).partitions.dom() == s.partitions.dom(),
{
    let r = VpRef { partition: ROOT, index: cpu };
    lemma_vp_update(s, r, Vp { regs: vmcall_return(s.vp(r).regs, outcome, len), ..s.vp(r) });
    assert(returned(s, cpu, outcome, len).partitions.dom() =~= s.partitions.dom());
}

/// The effect of a valid simple call preserves the invariant.
pub proof fn lemma_effect(s: State, cpu: CpuId, call: Call, out: Output, len: nat)
    requires
        inv(s),
        s.cpus.contains_key(cpu),
        s.cpus[cpu].mode is Root,
        valid(s, call),
        output(s, call, out),
    ensures
        inv(effect(s, cpu, call, out, len)),
        effect(s, cpu, call, out, len).cpus.dom() == s.cpus.dom(),
{
    match call {
        Call::CreatePartition { apic } => partition::proofs::lemma_create(s, out->id, apic),
        Call::DeletePartition { partition } => partition::proofs::lemma_delete(s, partition),
        Call::SetProperty { partition, prop: _, value: _ }
        | Call::SetMsrPolicy { partition, msrs: _ }
        | Call::SetHypercallPolicy { partition, codes: _ }
        | Call::FinalizePartition { partition } => partition::proofs::lemma_configure(
            s,
            partition,
            effect(s, cpu, call, out, len).partitions[partition],
        ),
        Call::CreateVp { vp, run_page } => vp::proofs::lemma_create(s, vp, run_page),
        Call::DeleteVp { vp } => vp::proofs::lemma_delete(s, vp),
        Call::DispatchVp { vp, dirty, event, window, .. } => {
            let x = vp::take_inputs(s, vp, dirty, event, window);
            vp::proofs::lemma_take_inputs(s, vp, dirty, event, window);
            let t = vp::apply_latches(x, vp);
            vp::proofs::lemma_apply_latches(x, vp);
            if out is Halt {
                vp::proofs::lemma_halt_now(t, cpu, vp, out->decision, len);
            } else {
                vp::proofs::lemma_dispatch(t, cpu, vp, len);
            }
        },
        Call::SetVpState { vp, regs, activity } => vp::proofs::lemma_set_state(
            s,
            vp,
            regs,
            activity,
            out->value,
        ),
        Call::SetVpCpuid { vp, entries } => vp::proofs::lemma_set_cpuid(s, vp, entries),
        Call::AssertInterrupt { vp, vector, .. } => vp::proofs::lemma_assert_interrupt(
            s,
            vp,
            vector,
            out,
        ),
        Call::AssertVirtualInterrupt { partition, .. } => interrupt::proofs::lemma_delivered(
            s,
            partition,
            out->took,
        ),
        _ => {},
    }
    assert(effect(s, cpu, call, out, len).cpus.dom() =~= s.cpus.dom());
}

/// A valid simple call's effect adds only CreatePartition's partition.
proof fn lemma_effect_partitions(s: State, cpu: CpuId, call: Call, out: Output, len: nat)
    requires
        s.partitions.contains_key(ROOT),
        valid(s, call),
    ensures
        call is CreatePartition ==> effect(s, cpu, call, out, len).partitions.dom()
            == s.partitions.dom().insert(out->id),
        !(call is CreatePartition) ==> effect(s, cpu, call, out, len).partitions.dom()
            <= s.partitions.dom(),
{
    let mid = effect(s, cpu, call, out, len);
    if call is CreatePartition {
        assert(mid.partitions.dom() =~= s.partitions.dom().insert(out->id));
    } else {
        assert(mid.partitions.dom() <= s.partitions.dom());
    }
}

/// Every simple call preserves the invariant, and adds only partitions with unused identifiers.
proof fn lemma_simple(pre: State, post: State, cpu: CpuId, call: Call, outcome: Outcome, len: nat)
    requires
        inv(pre),
        pre.cpus.contains_key(cpu),
        pre.cpus[cpu].mode is Root,
        simple(pre, post, cpu, call, outcome, len),
    ensures
        inv(post),
        forall|p: PartitionId| #[trigger]
            post.partitions.contains_key(p) && !pre.partitions.contains_key(p)
                ==> partition::unused(pre, p),
{
    if outcome.status == Some(Status::Success) {
        let out = outcome.out[0];
        let mid = effect(pre, cpu, call, out, len);
        lemma_effect(pre, cpu, call, out, len);
        lemma_effect_partitions(pre, cpu, call, out, len);
        if !(call is DispatchVp) {
            lemma_returned(mid, cpu, outcome, len);
        }
    } else {
        lemma_returned(pre, cpu, outcome, len);
    }
}

/// Every hypercall preserves the invariant, and adds only partitions with unused identifiers.
pub proof fn lemma_hypercall(
    pre: State,
    post: State,
    cpu: CpuId,
    call: Hypercall,
    outcome: Outcome,
    len: nat,
)
    requires
        inv(pre),
        hypercall(pre, post, cpu, call, outcome, len),
    ensures
        inv(post),
        forall|p: PartitionId| #[trigger]
            post.partitions.contains_key(p) && !pre.partitions.contains_key(p)
                ==> partition::unused(pre, p),
{
    match call {
        Hypercall::Simple { call } => lemma_simple(pre, post, cpu, call, outcome, len),
        Hypercall::Rep { reps, start } => {
            rep::proofs::lemma_reps(pre, reps, outcome.out, start, outcome.reps);
            lemma_returned(
                rep::after_reps(pre, reps, outcome.out, start, outcome.reps),
                cpu,
                outcome,
                len,
            );
        },
        Hypercall::Malformed { start: _, code: _ } => lemma_returned(pre, cpu, outcome, len),
    }
}

/// What pool moves keep: everything but pool frames, so whether a frame is root-owned, shared,
/// or a run page.
proof fn lemma_pool_moves_keep(a: State, b: State)
    requires
        pool_moves(a, b),
    ensures
        forall|f: Frame| #[trigger]
            a.frames.contains_key(f) ==> (a.frames[f] is Root) == (b.frames[f] is Root) && (
            a.frames[f] is Shared) == (b.frames[f] is Shared),
        forall|f: Frame| #[trigger] a.in_run_page(f) == b.in_run_page(f),
{
    assert forall|f: Frame| #[trigger] a.frames.contains_key(f) implies (a.frames[f] is Root) == (
    b.frames[f] is Root) && (a.frames[f] is Shared) == (b.frames[f] is Shared) by {
        if b.frames[f] != a.frames[f] {
            assert(b.frames.contains_key(f));
        }
    }
}

/// Pool moves don't change whether a rep other than a withdraw is valid: it reads the frames only
/// through whether they're root-owned or run pages, and the partitions, which pool moves keep.
proof fn lemma_rep_valid_moves(a: State, b: State, r: Rep)
    requires
        pool_moves(a, b),
        !(r is Withdraw),
    ensures
        rep::rep_valid(a, r) == rep::rep_valid(b, r),
{
    lemma_pool_moves_keep(a, b);
    assert(b.partitions == a.partitions);
    if let Rep::MapGpa { partition, gfn, frame, perms, large: true } = r {
        assert(a.aspace(partition) == b.aspace(partition));
        assert forall|h: Frame| #[trigger]
            b.frames.contains_key(h) == a.frames.contains_key(h) by {}
        if memory::map_large_valid(a, partition, gfn, frame, perms) {
            assert(memory::map_large_valid(b, partition, gfn, frame, perms));
        }
        if memory::map_large_valid(b, partition, gfn, frame, perms) {
            assert(memory::map_large_valid(a, partition, gfn, frame, perms));
        }
    }
}

/// Pool moves don't change whether a rep other than a withdraw can succeed, or its output, and
/// they commute with its effect, so hv may take and return pool frames while it runs a rep. (They
/// do change which frames a withdraw rep can pick.)
pub proof fn lemma_rep_pool_moves(a: State, b: State, r: Rep, out: Output)
    requires
        pool_moves(a, b),
        !(r is Withdraw),
    ensures
        rep::rep_valid(a, r) == rep::rep_valid(b, r),
        rep::rep_output(a, r) == rep::rep_output(b, r),
        rep::rep_ok(a, r, out) == rep::rep_ok(b, r, out),
        rep::rep_valid(a, r) ==> pool_moves(rep::rep_effect(a, r, out), rep::rep_effect(b, r, out)),
{
    lemma_pool_moves_keep(a, b);
    lemma_rep_valid_moves(a, b, r);
    if rep::rep_valid(a, r) {
        let ea = rep::rep_effect(a, r, out);
        let eb = rep::rep_effect(b, r, out);
        assert(eb.frames.dom() =~= ea.frames.dom());
        assert(eb.iotlb =~= ea.iotlb);
        assert(eb == State { frames: eb.frames, ..ea });
        assert forall|f: Frame| #[trigger]
            eb.frames.contains_key(f) && eb.frames[f] != ea.frames[f] implies {
            &&& ea.frames[f] is HvPool
            &&& match eb.frames[f] {
                FrameState::HvPool { user: Some(p) } => ea.partitions.contains_key(p),
                FrameState::HvPool { user: None } => true,
                _ => false,
            }
        } by {
            assert(b.frames.contains_key(f) && b.frames[f] != a.frames[f]);
        }
    }
}

/// Pool moves don't change whether a simple call is valid or what it may return, and they commute
/// with its effect.
pub proof fn lemma_call_pool_moves(
    a: State,
    b: State,
    cpu: CpuId,
    call: Call,
    out: Output,
    len: nat,
)
    requires
        pool_moves(a, b),
    ensures
        valid(a, call) == valid(b, call),
        output(a, call, out) == output(b, call, out),
        valid(a, call) ==> pool_moves(
            effect(a, cpu, call, out, len),
            effect(b, cpu, call, out, len),
        ),
{
    lemma_pool_moves_keep(a, b);
    reveal(vp::init_applied);
    reveal(partition::property_valid);
    if let Call::DispatchVp { vp, dirty, event, window, .. } = call {
        vp::proofs::lemma_latched_valid_same(a, b, vp, dirty, event, window);
    }
    if valid(a, call) {
        let ea = effect(a, cpu, call, out, len);
        let eb = effect(b, cpu, call, out, len);
        assert(eb.frames.dom() =~= ea.frames.dom());
        assert(eb == State { frames: eb.frames, ..ea });
        assert forall|f: Frame| #[trigger]
            eb.frames.contains_key(f) && eb.frames[f] != ea.frames[f] implies {
            &&& ea.frames[f] is HvPool
            &&& match eb.frames[f] {
                FrameState::HvPool { user: Some(p) } => ea.partitions.contains_key(p),
                FrameState::HvPool { user: None } => true,
                _ => false,
            }
        } by {
            assert(b.frames.contains_key(f) && b.frames[f] != a.frames[f]);
        }
    }
}

/// Pool moves commute with a run of reps without withdraws: whether the reps succeed, and the
/// state they end in up to pool moves, so hv may take and return pool frames anywhere in the run.
pub proof fn lemma_reps_pool_moves(
    a: State,
    b: State,
    reps: Seq<Rep>,
    outs: Seq<Output>,
    from: nat,
    to: nat,
)
    requires
        pool_moves(a, b),
        forall|i: int| from <= i < to ==> !(#[trigger] reps[i] is Withdraw),
    ensures
        rep::reps_succeed(a, reps, outs, from, to) == rep::reps_succeed(b, reps, outs, from, to),
        rep::reps_succeed(a, reps, outs, from, to) ==> pool_moves(
            rep::after_reps(a, reps, outs, from, to),
            rep::after_reps(b, reps, outs, from, to),
        ),
    decreases to - from,
{
    if from < to {
        let r = reps[from as int];
        lemma_rep_pool_moves(a, b, r, outs[0]);
        if rep::rep_ok(a, r, outs[0]) {
            lemma_reps_pool_moves(
                rep::rep_effect(a, r, outs[0]),
                rep::rep_effect(b, r, outs[0]),
                reps,
                outs.drop_first(),
                from + 1,
                to,
            );
        }
    }
}

/// Pool moves commute with resuming the root VP from its VMCALL.
pub proof fn lemma_returned_pool_moves(a: State, b: State, cpu: CpuId, outcome: Outcome, len: nat)
    requires
        pool_moves(a, b),
    ensures
        pool_moves(returned(a, cpu, outcome, len), returned(b, cpu, outcome, len)),
{
}

} // verus!
