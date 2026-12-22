// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's run that serves an exit itself (`child::serves_itself`), where hv-spec has a step of its
//! own for the exit rather than `exit::handled`, takes that step (T7): CPUID (`cpuid_return`), an
//! access to the hypercall page's MSRs (`page_access`) or to the VP index's and reference time's
//! (`time::time_access`), a fast call that hv refuses (`flush::fast_call`), and a flush, which hv
//! completes in the run, as the model's `fast_call` and then, once its targets let it, its
//! `FlushDone` (`flush::flush_done`); the other CPUs' steps may come in between. Each step changes
//! the VP only in its registers (`regs_only`, `lemma_own_step`, `lemma_flush_done`,
//! `lemma_flush_steps`), as `handled` does: the partition's hypercall page, reference TSC page and
//! flushes are the partition's, not the run's. The run keeps what the record's view holds besides
//! the registers (`child::Exited::served`), so, given that the record's registers are the ones
//! that the step gives, which hv-spec's opaque `cpuid_return`, `msr_read`, `msr_written` and
//! `msr_refused` leave open and `flush::fast_return` defines, the record holds the VP as the step
//! leaves it, and as the yield that may end the run then leaves it (`lemma_answered_a`,
//! `lemma_answered_b`, which `super::served` takes for `handled`).

use vstd::prelude::*;

use hv_spec::exit::time::time_exit;
use hv_spec::exit::{Exit, ExitInfo as Report, exit, page_exit, to_root};
use hv_spec::prim::{CpuId, ROOT};
use hv_spec::state::{RunState, State, Vp};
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

/// `regs_only` composes.
pub proof fn lemma_regs_only_trans(s: State, t: State, u: State, cpu: CpuId)
    requires
        regs_only(s, t, cpu),
        regs_only(t, u, cpu),
    ensures
        regs_only(s, u, cpu),
{
    assert(t.running(cpu) == s.running(cpu));
}

/// A child's flush, which hv completes in one run: the model's `fast_call` from `s` to `t`, the
/// other CPUs' steps from `t` to `w`, which wait for the flush's targets and leave the caller's
/// CPU and VP but for its registers (`regs_only`), and the flush's `FlushDone` from `w` to `u`,
/// change the VP only in its registers. With no steps in between, `w` is `t`.
pub proof fn lemma_flush_steps(
    s: State,
    t: State,
    w: State,
    u: State,
    cpu: CpuId,
    input: Option<Seq<u8>>,
    m: Report,
    n: Report,
)
    requires
        exit(s, t, cpu, Exit::FastCall { input }, m),
        regs_only(t, w, cpu),
        exit(w, u, cpu, Exit::FlushDone, n),
    ensures
        regs_only(s, u, cpu),
{
    lemma_own_step(s, t, cpu, Exit::FastCall { input }, m);
    lemma_regs_only_trans(s, t, w, cpu);
    lemma_flush_done(w, u, cpu, n);
    lemma_regs_only_trans(s, w, u, cpu);
}

/// A stage A VP's run that serves an exit itself, as `exited` says (`child::Exited::served`), from
/// a state `s` whose VP on CPU `cpu` the model holds as the view of the record that the exit left,
/// whatever its registers, run state and window request, to a state `t` that changes the VP only
/// in its registers (`regs_only`), to the record's: `t` holds the VP as the record's view, running.
/// The yield that may end the run then leaves the VP as the record's view (`exit::to_root`), which
/// the backend reports as `m`.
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
        regs_only(s, t, cpu),
        exited.rec.view(s.vp(s.running(cpu)).events).regs == t.vp(s.running(cpu)).regs,
    ensures
        ({
            let vp = s.vp(s.running(cpu));
            &&& t.vp(s.running(cpu)) == Vp {
                run: vp.run,
                window: vp.window,
                ..exited.rec.view(vp.events)
            }
            &&& to_root(t, cpu, Exit::Yield, m).vp(s.running(cpu)) == exited.rec.view(vp.events)
        }),
{
    let v = s.running(cpu);
    let vp = s.vp(v);
    reveal(Exited::served);
    assert(t.vp(v) == Vp { run: vp.run, window: vp.window, ..exited.rec.view(vp.events) });
    assert(t.running(cpu) == v);
    let w = to_root(t, cpu, Exit::Yield, m);
    assert(w.vp(v) == Vp { run: RunState::Idle, window: false, ..t.vp(v) });
}

/// A stage B VP's run that serves an exit itself, as `exited` says (`child::Exited::served`), from
/// a state `s` whose VP on CPU `cpu` the model holds, but for its registers, with APIC side `l` and
/// the PIC's vector `pic` in its run page, as the record that the exit left has it
/// (`stage_b::side::models`), to a state `t` that changes the VP only in its registers
/// (`regs_only`), to the record's model's: `t` holds the VP as the record's model with the same
/// side and vector, running. `l` and `pic` are the side and the vector once the handling's
/// displaced deliveries took their `Untake` steps (`stage_b::untake`). The yield that may end the
/// run then leaves the VP as that model (`exit::to_root`), which the backend reports as `m`.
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
            models(Vp { regs: exited.ran.view_b(l, pic).regs, ..vp }, exited.ran, l, pic)
        }),
        regs_only(s, t, cpu),
        exited.rec.view_b(l, pic).regs == t.vp(s.running(cpu)).regs,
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
