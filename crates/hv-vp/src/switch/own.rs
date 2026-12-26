// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's run that serves an exit itself (`child::serves_itself`), where hv-spec has a step of its
//! own for the exit rather than `exit::handled`, takes that step (T7): CPUID (`cpuid_return`), an
//! access to the hypercall page's MSRs (`page_access`) or to the VP index's and reference time's
//! (`time::time_access`), a fast call that hv refuses (`flush::fast_call`), and a flush, which hv
//! completes in the run, as the model's `fast_call` and then, once its targets let it, its
//! `FlushDone` (`flush::flush_done`). Each step changes the VP only in its registers (`regs_only`,
//! `lemma_own_step`, `lemma_flush_done`), as `handled` does: the partition's hypercall page,
//! reference TSC page and flushes are the partition's, not the run's. The steps that come between
//! a flush's `fast_call` and its `FlushDone`, which the VP doesn't take (hv-spec's
//! `system::elsewhere`), may also send the VP an IPI or an interrupt, so the flush keeps the VP but
//! for its registers and pending events (`system::stays`, `lemma_flush_steps`). The run keeps what
//! the record's view holds besides the registers (`child::Exited::served`), and the VP's slot
//! keeps its pending events, so, given that the record's registers are the ones that the step
//! gives, which hv-spec's `cpuid_return`, `msr_read`, `msr_written`, `msr_refused` and
//! `flush::fast_return` define, the record holds the VP as the step leaves it, and as the yield
//! that may end the run then leaves it (`lemma_answered_a`, `lemma_answered_b`, which
//! `super::served` takes for `handled`). `super::answered` proves that premise from what the run
//! ensures, under narrower premises that it names. In stage B, the record's model takes its
//! pending events from the APIC side, which must then hold the ones that reached the VP meanwhile;
//! for a flush, `super::flushed` narrows that to the events that the steps in between leave.

use vstd::prelude::*;

use hv_spec::exit::time::time_exit;
use hv_spec::exit::{Exit, ExitInfo as Report, exit, page_exit, to_root};
use hv_spec::invariant::inv;
use hv_spec::prim::{CpuId, ROOT};
use hv_spec::state::{RunState, State, Vp};
use hv_spec::system::proofs::elsewhere::{lemma_runs_stay, lemma_stays_trans};
use hv_spec::system::proofs::lemma_next;
use hv_spec::system::{Step, elsewhere, runs, stays};
use hv_virt::block::ControlBlock;

use crate::apic::history::LocalView;
use crate::child::Exited;
use crate::switch::stage_b::side::models;

verus! {

/// The steps from `s` to `t` leave CPU `cpu` as it is, and change the VP that it runs only in its
/// registers. Other CPUs may change.
pub open spec fn regs_only(s: State, t: State, cpu: CpuId) -> bool {
    let v = s.running(cpu);
    &&& t.cpus.contains_key(cpu) == s.cpus.contains_key(cpu)
    &&& t.cpus[cpu] == s.cpus[cpu]
    &&& t.vp(v) == Vp { regs: t.vp(v).regs, ..s.vp(v) }
}

/// Exit `x` of the VP on CPU `cpu` in `s` has a step of its own in hv-spec: CPUID, an access to the
/// hypercall page's MSRs or to the VP index's and reference time's, or a fast call, which a refusal
/// ends and a flush starts.
pub open spec fn own_step(s: State, cpu: CpuId, x: Exit) -> bool {
    let v = s.running(cpu);
    match x {
        Exit::Cpuid { .. } => true,
        Exit::Msr { .. } => page_exit(v, x) || time_exit(v, x),
        Exit::FastCall { .. } => true,
        _ => false,
    }
}

/// An exit's own step (`own_step`) changes the VP only in its registers (`regs_only`).
pub proof fn lemma_own_step(s: State, t: State, cpu: CpuId, x: Exit, m: Report)
    requires
        exit(s, t, cpu, x, m),
        own_step(s, cpu, x),
    ensures
        regs_only(s, t, cpu),
{
}

/// A flush's completion, the model's `FlushDone`, changes the VP only in its registers.
pub proof fn lemma_flush_done(s: State, t: State, cpu: CpuId, m: Report)
    requires
        exit(s, t, cpu, Exit::FlushDone, m),
    ensures
        regs_only(s, t, cpu),
{
}

/// A change to the VP's registers alone (`regs_only`) keeps the VP (hv-spec's `system::stays`).
pub proof fn lemma_regs_only_stays(s: State, t: State, cpu: CpuId)
    requires
        regs_only(s, t, cpu),
    ensures
        stays(s, t, cpu),
{
}

/// A child's flush, which hv completes in one run: the model's `fast_call` from `s` to `t`, the
/// steps `steps` from `t` to `w` that the VP doesn't take (hv-spec's `system::elsewhere`), which
/// come while hv waits for the flush's targets, and the flush's `FlushDone` from `w` to `u`, keep
/// the VP but for its registers and pending events (`system::stays`). The steps in between are the
/// other CPUs', the root's calls, and the devices', the platform's, the caches' and the pool's:
/// they leave the caller's CPU as it is but for its caches, and may send the VP an IPI or an
/// interrupt (`system::proofs::elsewhere::lemma_runs_stay`). With no steps in between, `w` is `t`.
pub proof fn lemma_flush_steps(
    s: State,
    t: State,
    steps: Seq<Step>,
    w: State,
    u: State,
    cpu: CpuId,
    input: Option<Seq<u8>>,
    m: Report,
    n: Report,
)
    requires
        inv(s),
        exit(s, t, cpu, Exit::FastCall { input }, m),
        runs(t, steps, w),
        forall|i: int| 0 <= i < steps.len() ==> elsewhere(#[trigger] steps[i], cpu),
        exit(w, u, cpu, Exit::FlushDone, n),
    ensures
        stays(s, u, cpu),
{
    lemma_own_step(s, t, cpu, Exit::FastCall { input }, m);
    lemma_regs_only_stays(s, t, cpu);
    lemma_next(s, t, Step::Exit { cpu, exit: Exit::FastCall { input }, info: m });
    lemma_runs_stay(t, steps, w, cpu);
    lemma_stays_trans(s, t, w, cpu);
    lemma_flush_done(w, u, cpu, n);
    lemma_regs_only_stays(w, u, cpu);
    lemma_stays_trans(s, w, u, cpu);
}

/// A stage A VP's run that serves an exit itself, as `exited` says (`child::Exited::served`), from
/// a state `s` whose VP on CPU `cpu` the model holds as the view of the record that the exit left,
/// whatever its registers, run state and window request, to a state `t` that keeps the VP but for
/// its registers and pending events (hv-spec's `system::stays`), to the record's: `t` holds the VP
/// as the record's view with `t`'s pending events, which the VP's slot keeps rather than its
/// record, running. The yield that may end the run then leaves the VP as that view
/// (`exit::to_root`), which the backend reports as `m`.
pub proof fn lemma_answered_a<B: ControlBlock>(
    s: State,
    t: State,
    cpu: CpuId,
    exited: Exited<B>,
    m: Report,
)
    requires
        exited.served(),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        ({
            let vp = s.vp(s.running(cpu));
            vp == Vp { run: vp.run, window: vp.window, regs: vp.regs, ..exited.ran.view(vp.events) }
        }),
        stays(s, t, cpu),
        ({
            let v = s.running(cpu);
            exited.rec.view(t.vp(v).events).regs == t.vp(v).regs
        }),
    ensures
        ({
            let v = s.running(cpu);
            let vp = s.vp(v);
            let events = t.vp(v).events;
            &&& t.vp(v) == Vp { run: vp.run, window: vp.window, ..exited.rec.view(events) }
            &&& to_root(t, cpu, Exit::Yield, m).vp(v) == exited.rec.view(events)
        }),
{
    let v = s.running(cpu);
    let vp = s.vp(v);
    let events = t.vp(v).events;
    reveal(Exited::served);
    assert(t.vp(v) == Vp { run: vp.run, window: vp.window, ..exited.rec.view(events) });
    assert(t.running(cpu) == v);
    let w = to_root(t, cpu, Exit::Yield, m);
    assert(w.vp(v) == Vp { run: RunState::Idle, window: false, ..t.vp(v) });
}

/// A stage B VP's run that serves an exit itself, as `exited` says (`child::Exited::served`), from
/// a state `s` whose VP on CPU `cpu` the model holds, but for its registers and pending events,
/// with APIC side `l` and the PIC's vector `pic` in its run page, as the record that the exit left
/// has it (`stage_b::side::models`), to a state `t` that keeps the VP but for its registers and
/// pending events (hv-spec's `system::stays`), with the record's model's registers and pending
/// events: `t` holds the VP as the record's model with the same side and vector, running. `l` and
/// `pic` are the side and the vector once the handling's displaced deliveries took their `Untake`
/// steps (`stage_b::untake`), and, for a flush, once the side took the events that reached the VP
/// while hv waited for the flush's targets. The yield that may end the run then leaves the VP as
/// that model (`exit::to_root`), which the backend reports as `m`.
pub proof fn lemma_answered_b<B: ControlBlock>(
    s: State,
    t: State,
    cpu: CpuId,
    exited: Exited<B>,
    l: LocalView,
    pic: Option<u8>,
    m: Report,
)
    requires
        exited.served(),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        ({
            let vp = s.vp(s.running(cpu));
            let x = exited.ran.view_b(l, pic);
            models(Vp { regs: x.regs, events: x.events, ..vp }, exited.ran, l, pic)
        }),
        stays(s, t, cpu),
        exited.rec.view_b(l, pic).regs == t.vp(s.running(cpu)).regs,
        exited.rec.view_b(l, pic).events == t.vp(s.running(cpu)).events,
    ensures
        models(t.vp(s.running(cpu)), exited.rec, l, pic),
        to_root(t, cpu, Exit::Yield, m).vp(s.running(cpu)) == exited.rec.view_b(l, pic),
{
    let v = s.running(cpu);
    let vp = s.vp(v);
    reveal(Exited::served);
    assert(t.vp(v) == Vp { run: vp.run, window: vp.window, ..exited.rec.view_b(l, pic) });
    assert(t.running(cpu) == v);
    let w = to_root(t, cpu, Exit::Yield, m);
    assert(w.vp(v) == Vp { run: RunState::Idle, window: false, ..t.vp(v) });
}

} // verus!
