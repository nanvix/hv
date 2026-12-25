// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The steps that a child VP doesn't take keep it while its CPU runs it (`system::stays`): the CPU
//! keeps its mode, and the VP changes only in its registers and its pending events. Such steps
//! (`system::elsewhere`) are the other CPUs', the root's calls, the devices' and the platform's,
//! and the caches' and the pool's. Only the VP's own steps change its run state, activity, run
//! page, CPUID table or window request, and only the CPU's own exits change its mode: the other
//! CPUs' VPs are other VPs (`invariant::inv_vps`), and the root's calls act on idle VPs, on
//! partitions in setup, or on the VP's events, through `AssertInterrupt` (`calls`). An IPI that the
//! VP sent itself keeps it, too (`system::beside`): each receiver's delivery is a step after the send,
//! and changes only the receiver's pending events and vLAPIC, also where that's the VP itself. A run
//! of such steps keeps the VP too (`lemma_runs_stay`), as T7 needs for the steps that come between two
//! of a child's run, or between its flush and the completion, and keeps the flush, with its reps, and
//! the VP's registers, but a stage B VP's vLAPIC (`system::keeps_wait`): the other VPs' flushes add
//! waits of their own, and their entries and completions only drop targets.
use vstd::prelude::*;

use crate::abi::apic::{APIC_IRR0, base, count, deadline, regs_of, vlapic_names, written_regs};
use crate::env::{ipi_event, received};
use crate::exit::{Exit, ExitInfo, exit, flush};
use crate::invariant::*;
use crate::prim::*;
use crate::state::proofs::lemma_running;
use crate::state::*;
use crate::system::proofs::lemma_next;
use crate::system::*;

pub mod calls;
pub mod wait;

verus! {

/// `stays` composes.
pub proof fn lemma_stays_trans(s: State, t: State, u: State, cpu: CpuId)
    requires
        stays(s, t, cpu),
        stays(t, u, cpu),
    ensures
        stays(s, u, cpu),
{
    assert(t.running(cpu) == s.running(cpu));
}

/// `keeps_wait` composes, while the CPU runs the same VP.
pub proof fn lemma_keeps_trans(s: State, t: State, u: State, cpu: CpuId)
    requires
        stays(s, t, cpu),
        keeps_wait(s, t, cpu),
        keeps_wait(t, u, cpu),
    ensures
        keeps_wait(s, u, cpu),
{
    assert(t.running(cpu) == s.running(cpu));
}

/// What a write of the vLAPIC sets of a VP's registers is the vLAPIC's.
proof fn lemma_written_kept(regs: Regs, a: Apic, base: u64, deadline: u64, c: Count)
    ensures
        written_regs(regs, a, base, deadline, c).remove_keys(vlapic_names()) == regs.remove_keys(
            vlapic_names(),
        ),
{
    let irr = Set::<nat>::range(APIC_IRR0, APIC_IRR0 + 8);
    assert forall|n: nat| #[trigger]
        regs_of(a, false).remove_keys(irr).contains_key(n) implies vlapic_names().contains(n) by {}
    assert(written_regs(regs, a, base, deadline, c).remove_keys(vlapic_names())
        =~= regs.remove_keys(vlapic_names()));
}

/// A receipt changes only a VP's vLAPIC among its registers (`env::received`).
pub proof fn lemma_received_kept(x: Vp, v: VpRef, e: Event, receipt: Receipt)
    ensures
        received(x, v, e, receipt).regs.remove_keys(vlapic_names()) == x.regs.remove_keys(
            vlapic_names(),
        ),
{
    if let Receipt::Fixed { apic } = receipt {
        lemma_written_kept(x.regs, apic, base(x.regs), deadline(x.regs), count(x.regs));
    }
}

/// An exit of the VP on another CPU, `c`, keeps the child VP on `cpu`: the two VPs differ, and the
/// exit changes only its own VP, its partition's hypercall page, marks and waits, and, as it
/// returns to the root, CPU `c` and its root VP.
#[verifier::spinoff_prover]
proof fn lemma_exit_stays(s: State, t: State, c: CpuId, x: Exit, info: ExitInfo, cpu: CpuId)
    requires
        inv(s),
        exit(s, t, c, x, info),
        s.cpus.contains_key(cpu),
        s.cpus[cpu].mode is Child,
        c != cpu,
    ensures
        stays(s, t, cpu),
        keeps_wait(s, t, cpu),
{
    let w = s.running(c);
    lemma_running(s, c);
    lemma_running(s, cpu);
    assert(w != s.running(cpu));
    match x {
        Exit::FastCall { input } => {
            crate::exit::proofs::lemma_fast_call_shape(
                s,
                w,
                flush::child_call(s.vp(w).regs, input),
                info,
            );
        },
        Exit::FlushDone => crate::exit::proofs::lemma_flush_done_shape(s, w, info),
        _ => {},
    }
}

/// Every step `elsewhere`, and an IPI of the VP's own (`beside`), keeps the child VP on `cpu`.
pub proof fn lemma_step_stays(s: State, t: State, step: Step, cpu: CpuId)
    requires
        inv(s),
        next(s, t, step),
        s.cpus.contains_key(cpu),
        s.cpus[cpu].mode is Child,
        beside(step, cpu),
    ensures
        stays(s, t, cpu),
        keeps_wait(s, t, cpu),
{
    lemma_running(s, cpu);
    match step {
        Step::Hypercall { cpu: c, call, outcome, len } => {
            calls::lemma_call_stays(s, t, c, call, outcome, len, cpu);
        },
        Step::Exit { cpu: c, exit: x, info } => lemma_exit_stays(s, t, c, x, info, cpu),
        Step::Ipi { cpu: c, target, kind, receipt } => {
            lemma_received_kept(s.vp(target), target, ipi_event(s.running(c), kind), receipt);
        },
        Step::InterruptVisit { vp, take: Some((vector, receipt)), .. } => {
            let e = Event { source: IrqSource::Vmm, vector };
            lemma_received_kept(s.vp(vp), vp, e, receipt);
        },
        Step::Expire { vp, apic, deadline, count } => {
            let regs = s.vp(vp).regs;
            lemma_written_kept(regs, apic, base(regs), deadline, count);
        },
        Step::Inject { cpu: c, .. } | Step::Untake { cpu: c, .. } | Step::Run { cpu: c, .. } => {
            lemma_running(s, c);
        },
        _ => {},
    }
}

/// Every run of steps `elsewhere`, and of IPIs of the VP's own (`beside`), keeps the child VP on `cpu`.
pub proof fn lemma_runs_stay(s: State, steps: Seq<Step>, t: State, cpu: CpuId)
    requires
        inv(s),
        runs(s, steps, t),
        s.cpus.contains_key(cpu),
        s.cpus[cpu].mode is Child,
        forall|i: int| 0 <= i < steps.len() ==> beside(#[trigger] steps[i], cpu),
    ensures
        stays(s, t, cpu),
        keeps_wait(s, t, cpu),
    decreases steps.len(),
{
    if steps.len() > 0 {
        let mid = choose|mid: State| #[trigger]
            next(s, mid, steps[0]) && runs(mid, steps.drop_first(), t);
        assert(beside(steps[0], cpu));
        lemma_step_stays(s, mid, steps[0], cpu);
        lemma_next(s, mid, steps[0]);
        assert forall|i: int| 0 <= i < steps.drop_first().len() implies beside(
            #[trigger] steps.drop_first()[i],
            cpu,
        ) by {
            assert(beside(steps[i + 1], cpu));
        }
        lemma_runs_stay(mid, steps.drop_first(), t, cpu);
        lemma_stays_trans(s, mid, t, cpu);
        lemma_keeps_trans(s, mid, t, cpu);
    }
}

} // verus!
