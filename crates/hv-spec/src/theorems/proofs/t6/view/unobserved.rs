// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T6 over child `p`'s view: every step that `p` doesn't take part in leaves its view as it is
//! (`lemma_unobserved`). Such a step changes other partitions' VPs, the root VP's registers, frames,
//! caches, or generations, or which CPUs run other partitions' VPs, never what `p` observes.
use vstd::prelude::*;

use super::*;
use crate::hypercall::rep;

verus! {

/// The steps outside hv's handlers that `p` doesn't take part in keep its view.
pub proof fn lemma_unobserved_env(s: State, step: Step, t: State, p: PartitionId)
    requires
        p != ROOT,
        next(s, t, step),
        !observed(s, step, p),
        !(step is Hypercall),
        !(step is Exit),
        !(step is Inject),
        !(step is Untake),
    ensures
        keeps_view(s, t, p),
{
    match step {
        Step::Run { cpu, regs } => lemma_keeps_view_vp(s, p, s.running(cpu), t.vp(s.running(cpu))),
        Step::DeviceInterrupt { route } => lemma_keeps_view_vp(
            s,
            p,
            route.target,
            t.vp(route.target),
        ),
        Step::PlatformNmi { cpu } | Step::InterruptReturn { cpu, .. } => {
            let r = VpRef { partition: ROOT, index: cpu };
            lemma_keeps_view_vp(s, p, r, t.vp(r));
        },
        Step::Ipi { target, .. } => lemma_keeps_view_vp(s, p, target, t.vp(target)),
        Step::Expire { vp, .. } | Step::InterruptVisit { vp, .. } => {
            lemma_keeps_view_vp(s, p, vp, t.vp(vp));
        },
        Step::Invalidate { partition } => lemma_keeps_view_shrunk(
            s,
            p,
            partition,
            s.aspace(partition),
        ),
        _ => {
            assert(t.cpus.dom() =~= s.cpus.dom());
            lemma_keeps_view_caches(s, t, p);
        },
    }
}

/// An exit, an injection, or an event put back at a VP outside `p` keeps `p`'s view.
pub proof fn lemma_unobserved_exit(s: State, step: Step, t: State, p: PartitionId)
    requires
        p != ROOT,
        next(s, t, step),
        !observed(s, step, p),
        step is Exit || step is Inject || step is Untake,
    ensures
        keeps_view(s, t, p),
{
    match step {
        Step::Exit { cpu, exit, info } => {
            let v = s.running(cpu);
            if t == crate::exit::to_root(s, cpu, exit, info) {
                lemma_keeps_view_to_root(s, p, cpu, exit, info);
            } else if (exit is StageBHlt && !(exit->decision is Wake)) || (exit is Apic
                && crate::exit::eoi_broadcast(exit->result)) {
                // A stage B HLT or EOI broadcast that returns to the root stops the VP as
                // `to_root` does.
                let r = VpRef { partition: ROOT, index: cpu };
                let stopped = s.with_vp(v, t.vp(v));
                let resumed = stopped.with_vp(r, t.vp(r));
                lemma_keeps_view_vp(s, p, v, t.vp(v));
                lemma_keeps_view_vp(stopped, p, r, t.vp(r));
                lemma_keeps_view_trans(s, stopped, resumed, p);
                lemma_keeps_view_cpu(resumed, p, cpu, t.cpus[cpu]);
                lemma_keeps_view_trans(s, resumed, t, p);
            } else if crate::exit::page_exit(v, exit) || crate::exit::time::time_exit(v, exit)
                || exit is FastCall || exit is FlushDone {
                assert(t.partitions =~= s.partitions.insert(
                    v.partition,
                    t.partitions[v.partition],
                ));
                lemma_keeps_view_other(s, t, p, v.partition);
            } else {
                lemma_keeps_view_vp(s, p, v, t.vp(v));
                assert(t == s.with_vp(v, t.vp(v)));
            }
        },
        Step::Inject { cpu, event } => lemma_keeps_view_vp(
            s,
            p,
            s.running(cpu),
            t.vp(s.running(cpu)),
        ),
        Step::Untake { cpu, event } => lemma_keeps_view_vp(
            s,
            p,
            s.running(cpu),
            t.vp(s.running(cpu)),
        ),
        _ => {},
    }
}

/// DispatchVp's part of `lemma_unobserved_effect`: a dispatch of a VP outside `p` keeps `p`'s
/// view, whether it enters the VP or returns at once. It's a lemma of its own, with its own prover,
/// which keeps both within the rlimit.
#[verifier::spinoff_prover]
proof fn lemma_unobserved_dispatch(
    s: State,
    p: PartitionId,
    cpu: CpuId,
    call: Call,
    out: Output,
    len: nat,
)
    requires
        p != ROOT,
        s.cpus.contains_key(cpu),
        s.cpus[cpu].mode is Root,
        valid(s, call),
        output(s, call, out),
        !names(call, p),
        call is DispatchVp,
    ensures
        keeps_view(s, effect(s, cpu, call, out, len), p),
{
    let t = effect(s, cpu, call, out, len);
    match call {
        Call::DispatchVp { vp, dirty, event, window, .. } => {
            let taken = crate::hypercall::vp::take_inputs(s, vp, dirty, event, window);
            lemma_keeps_view_vp(s, p, vp, taken.vp(vp));
            let inputs = crate::hypercall::vp::apply_latches(taken, vp);
            if taken.partitions[vp.partition].apic {
                lemma_keeps_view_vp(taken, p, vp, inputs.vp(vp));
            }
            lemma_keeps_view_trans(s, taken, inputs, p);
            if out is Halt && !(out->decision is Wake) {
                // The call returns at once: only the VP's window request and the root VP's
                // registers change.
                let r = VpRef { partition: ROOT, index: cpu };
                let kept = inputs.with_vp(vp, t.vp(vp));
                lemma_keeps_view_vp(inputs, p, vp, t.vp(vp));
                lemma_keeps_view_trans(s, inputs, kept, p);
                lemma_keeps_view_vp(kept, p, r, t.vp(r));
                assert(t == kept.with_vp(r, t.vp(r)));
                lemma_keeps_view_trans(s, kept, t, p);
            } else {
                // The call enters the VP, active if it slept.
                let entered = if out is Halt {
                    inputs.with_vp(vp, Vp { activity: Activity::Active, ..inputs.vp(vp) })
                } else {
                    inputs
                };
                if out is Halt {
                    lemma_keeps_view_vp(inputs, p, vp, entered.vp(vp));
                    lemma_keeps_view_trans(s, inputs, entered, p);
                }
                let cleared = crate::exit::flush::fresh(entered, vp);
                let running = cleared.with_vp(vp, t.vp(vp));
                assert(cleared.partitions =~= entered.partitions.insert(
                    vp.partition,
                    cleared.partitions[vp.partition],
                ));
                lemma_keeps_view_other(entered, cleared, p, vp.partition);
                lemma_keeps_view_trans(s, entered, cleared, p);
                lemma_keeps_view_vp(cleared, p, vp, t.vp(vp));
                lemma_keeps_view_trans(s, cleared, running, p);
                lemma_keeps_view_cpu(running, p, cpu, t.cpus[cpu]);
                lemma_keeps_view_trans(s, running, t, p);
            }

        },
        _ => {},
    }
}

/// The effect of a valid simple call that neither names `p` nor creates it keeps `p`'s view.
#[verifier::spinoff_prover]
pub proof fn lemma_unobserved_effect(
    s: State,
    p: PartitionId,
    cpu: CpuId,
    call: Call,
    out: Output,
    len: nat,
)
    requires
        p != ROOT,
        s.cpus.contains_key(cpu),
        s.cpus[cpu].mode is Root,
        valid(s, call),
        output(s, call, out),
        !names(call, p),
        !(call is CreatePartition && out == (Output::Partition { id: p })),
    ensures
        keeps_view(s, effect(s, cpu, call, out, len), p),
{
    let t = effect(s, cpu, call, out, len);
    match call {
        Call::CreatePartition { .. } => lemma_keeps_view_other(s, t, p, out->id),
        Call::DeletePartition { partition } => {
            assert(t.cpus.dom() =~= s.cpus.dom());
            assert forall|c: CpuId| #[trigger] runs_vp_of(t, c, p) == runs_vp_of(s, c, p) by {}
            assert forall|d: DomainId| #[trigger] domain_of(t, d, p) == domain_of(s, d, p) by {}
            assert forall|dev: DeviceId| #[trigger]
                device_of(t, dev, p) == device_of(s, dev, p) by {
                if s.devices.contains_key(dev) {
                    assert(domain_of(t, s.devices[dev], p) == domain_of(s, s.devices[dev], p));
                }
            }
        },
        Call::SetProperty { partition, .. } => lemma_keeps_view_other(s, t, p, partition),
        Call::SetMsrPolicy { partition, .. } => lemma_keeps_view_other(s, t, p, partition),
        Call::SetHypercallPolicy { partition, .. } => lemma_keeps_view_other(s, t, p, partition),
        Call::FinalizePartition { partition } => lemma_keeps_view_other(s, t, p, partition),
        Call::CreateVp { vp, .. } => lemma_keeps_view_vp(s, p, vp, t.vp(vp)),
        Call::DeleteVp { vp } => {
            let u = s.with_partition(vp.partition, t.partitions[vp.partition]);
            lemma_keeps_view_other(s, u, p, vp.partition);
        },
        Call::DispatchVp { .. } => lemma_unobserved_dispatch(s, p, cpu, call, out, len),
        Call::SetVpState { vp, regs, activity } => {
            let set = s.with_vp(vp, t.vp(vp));
            lemma_keeps_view_vp(s, p, vp, t.vp(vp));
            if regs.contains_key(crate::hypercall::vp::tsc_register()) || !regs.dom().disjoint(
                crate::hypercall::vp::page_registers(),
            ) {
                assert(t.partitions =~= set.partitions.insert(
                    vp.partition,
                    t.partitions[vp.partition],
                ));
                lemma_keeps_view_other(set, t, p, vp.partition);
                lemma_keeps_view_trans(s, set, t, p);
            }
        },
        Call::SetVpCpuid { vp, .. } => lemma_keeps_view_vp(s, p, vp, t.vp(vp)),
        Call::AssertInterrupt { vp, .. } => lemma_keeps_view_vp(s, p, vp, t.vp(vp)),
        Call::AssertVirtualInterrupt { partition, .. } => lemma_keeps_view_other(
            s,
            t,
            p,
            partition,
        ),
        _ => {},
    }
}

/// A rep that doesn't name `p` keeps its view. A deposit drops its frame from every domain, but
/// `p`'s domains map only frames shared with `p`, and a deposited frame is the root's.
pub proof fn lemma_unobserved_rep(s: State, r: Rep, out: Output, p: PartitionId)
    requires
        inv(s),
        p != ROOT,
        rep::rep_ok(s, r, out),
        !rep_names(r, p),
    ensures
        keeps_view(s, rep::rep_effect(s, r, out), p),
{
    let t = rep::rep_effect(s, r, out);
    match r {
        Rep::Deposit { frame } => {
            let a = crate::hypercall::spec::drop_frame(s.aspace(ROOT), frame);
            let h = s.shrunk(ROOT, a);
            lemma_keeps_view_shrunk(s, p, ROOT, a);
            assert forall|d: DomainId| #[trigger] domain_of(s, d, p) implies t.domains[d]
                == s.domains[d] by {
                let m = s.domains[d].map;
                assert forall|g: Gfn| #[trigger] m.contains_key(g) implies m[g].frame != frame by {
                    assert(s.aspace(p).contains_key(g));
                }
                assert(crate::hypercall::spec::drop_frame(m, frame) =~= m);
            }
            assert(t.cpus == h.cpus);
            assert forall|c: CpuId| #[trigger] runs_vp_of(t, c, p) == runs_vp_of(s, c, p) by {
                assert(runs_vp_of(h, c, p) == runs_vp_of(s, c, p));
            }
        },
        Rep::Withdraw => {
            assert forall|d: DomainId| #[trigger] domain_of(t, d, p) == domain_of(s, d, p) by {}
            assert forall|dev: DeviceId| #[trigger]
                device_of(t, dev, p) == device_of(s, dev, p) by {
                if s.devices.contains_key(dev) {
                    assert(domain_of(t, s.devices[dev], p) == domain_of(s, s.devices[dev], p));
                }
            }
        },
        Rep::MapGpa { partition, gfn, frame, perms, large } => {
            let u = s.with_partition(partition, t.partitions[partition]);
            lemma_keeps_view_other(s, u, p, partition);
            assert(t == State { frames: t.frames, ..u });
        },
        Rep::UnmapGpa { partition, gfn, large } => {
            if t != s {
                let a = t.aspace(partition);
                let h = s.shrunk(partition, a);
                lemma_keeps_view_shrunk(s, p, partition, a);
                assert(t.cpus == h.cpus);
                assert forall|c: CpuId| #[trigger] runs_vp_of(t, c, p) == runs_vp_of(s, c, p) by {
                    assert(runs_vp_of(h, c, p) == runs_vp_of(s, c, p));
                }
                assert forall|d: DomainId| #[trigger] domain_of(t, d, p) == domain_of(s, d, p) by {}
            }
        },
        Rep::ProtectGpa { partition, gfn, perms, large } => {
            let a = t.aspace(partition);
            let h = s.shrunk(partition, a);
            lemma_keeps_view_shrunk(s, p, partition, a);
            assert(t.cpus == h.cpus);
            assert forall|c: CpuId| #[trigger] runs_vp_of(t, c, p) == runs_vp_of(s, c, p) by {
                assert(runs_vp_of(h, c, p) == runs_vp_of(s, c, p));
            }
            assert forall|d: DomainId| #[trigger] domain_of(t, d, p) == domain_of(s, d, p) by {}
        },
        Rep::QueryGpa { .. } => {},
    }
}

/// Reps `from` to `to` (excluded) of `reps`, none of which names `p`, keep `p`'s view.
pub proof fn lemma_unobserved_reps(
    s: State,
    reps: Seq<Rep>,
    outs: Seq<Output>,
    from: nat,
    to: nat,
    p: PartitionId,
)
    requires
        inv(s),
        p != ROOT,
        rep::reps_succeed(s, reps, outs, from, to),
        to <= reps.len(),
        forall|i: int| from <= i < to ==> !#[trigger] rep_names(reps[i], p),
    ensures
        keeps_view(s, rep::after_reps(s, reps, outs, from, to), p),
    decreases to - from,
{
    if from < to {
        let r = reps[from as int];
        let next = rep::rep_effect(s, r, outs[0]);
        assert(!rep_names(reps[from as int], p));
        lemma_unobserved_rep(s, r, outs[0], p);
        rep::proofs::lemma_rep(s, r, outs[0]);
        lemma_unobserved_reps(next, reps, outs.drop_first(), from + 1, to, p);
        lemma_keeps_view_trans(s, next, rep::after_reps(s, reps, outs, from, to), p);
    }
}

/// A hypercall that isn't on `p`'s behalf keeps `p`'s view.
pub proof fn lemma_unobserved_call(
    s: State,
    t: State,
    p: PartitionId,
    cpu: CpuId,
    call: Hypercall,
    outcome: Outcome,
    len: nat,
)
    requires
        inv(s),
        p != ROOT,
        hypercall(s, t, cpu, call, outcome, len),
        !on_behalf(call, outcome, p),
    ensures
        keeps_view(s, t, p),
{
    match call {
        Hypercall::Simple { call } => {
            if outcome.status == Some(Status::Success) {
                let out = outcome.out[0];
                assert(outcome.out =~= seq![out]);
                let e = effect(s, cpu, call, out, len);
                lemma_unobserved_effect(s, p, cpu, call, out, len);
                if !(call is DispatchVp) {
                    lemma_keeps_view_returned(e, p, cpu, outcome, len);
                    lemma_keeps_view_trans(s, e, t, p);
                }
            } else {
                lemma_keeps_view_returned(s, p, cpu, outcome, len);
            }
        },
        Hypercall::Rep { reps, start } => {
            let mid = rep::after_reps(s, reps, outcome.out, start, outcome.reps);
            assert forall|i: int| start <= i < outcome.reps implies !#[trigger] rep_names(
                reps[i],
                p,
            ) by {}
            lemma_unobserved_reps(s, reps, outcome.out, start, outcome.reps, p);
            lemma_keeps_view_returned(mid, p, cpu, outcome, len);
            lemma_keeps_view_trans(s, mid, t, p);
        },
        Hypercall::Malformed { .. } => lemma_keeps_view_returned(s, p, cpu, outcome, len),
    }
}

/// Every step that child `p` doesn't take part in leaves its view as it is.
pub proof fn lemma_unobserved(s: State, step: Step, t: State, p: PartitionId)
    requires
        inv(s),
        p != ROOT,
        next(s, t, step),
        !observed(s, step, p),
    ensures
        observe(t, p) == observe(s, p),
{
    match step {
        Step::Hypercall { cpu, call, outcome, len } => {
            lemma_unobserved_call(s, t, p, cpu, call, outcome, len);
        },
        Step::Exit { .. } | Step::Inject { .. } | Step::Untake { .. } => lemma_unobserved_exit(
            s,
            step,
            t,
            p,
        ),
        _ => lemma_unobserved_env(s, step, t, p),
    }
    lemma_keeps_view(s, t, p);
}

} // verus!
