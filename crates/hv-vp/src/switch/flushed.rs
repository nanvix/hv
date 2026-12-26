// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's run that serves a child's flush (`child::fast`), which hv completes in the run, takes
//! hv-spec's `exit::flush::fast_call`, the steps that come while hv waits for the flush's targets,
//! which the VP doesn't take (`system::elsewhere`), and `FlushDone` (T7). The flush as a whole keeps
//! the VP but for its registers and pending events (`own::lemma_flush_steps`), so the record holds
//! the VP as the three leave it, and as the yield that may end the run then leaves it, given that
//! its registers are the ones that `exit::flush::fast_return` gives (`lemma_flushed_a`,
//! `lemma_flushed_b`), which `super::answered::lemma_flush_regs` proves under narrower premises
//! that it names.
//!
//! A stage A VP's slot keeps its pending events. A stage B VP's model takes them from its APIC side
//! and its run page's PIC vector (`record::Record::view_b`). The caller's own two steps keep its
//! events (`own::regs_only`), so the events that the side and the vector must hold are the ones
//! that the other CPUs', the root's and the devices' steps leave at the wait's end (`w`'s), not
//! the flush's (`lemma_flushed_b`). That the side holds them is the events premise of
//! docs/composition.md: the deliveries that reach the side during the wait, which the caller's CPU
//! doesn't write, are those steps' receipts.

use vstd::prelude::*;

use hv_abi_verus::hypercall::status;
use hv_spec::exit::flush::{child_call, fast_return};
use hv_spec::exit::{Exit, ExitInfo as Report, exit, to_root};
use hv_spec::invariant::inv;
use hv_spec::prim::{CpuId, ROOT};
use hv_spec::state::{State, Vp};
use hv_spec::system::proofs::elsewhere::{lemma_runs_stay, lemma_stays_trans};
use hv_spec::system::proofs::lemma_next;
use hv_spec::system::{Step, elsewhere, keeps_wait, runs};
use hv_virt::block::ControlBlock;

use crate::apic::history::LocalView;
use crate::child::Exited;
use crate::switch::own::{
    lemma_answered_a, lemma_answered_b, lemma_flush_done, lemma_flush_steps, lemma_own_step,
    lemma_regs_only_stays,
};
use crate::switch::stage_b::side::models;

verus! {

/// A child's flush, as hv completes it in one run, from `s`: the model's `fast_call` to `t`, the
/// steps `steps` to `w` that the VP on CPU `cpu` doesn't take, and its `FlushDone` to `u`.
pub open spec fn flush_run(
    s: State,
    t: State,
    steps: Seq<Step>,
    w: State,
    u: State,
    cpu: CpuId,
    input: Option<Seq<u8>>,
    m: Report,
    n: Report,
) -> bool {
    &&& inv(s)
    &&& exit(s, t, cpu, Exit::FastCall { input }, m)
    &&& runs(t, steps, w)
    &&& forall|i: int| 0 <= i < steps.len() ==> elsewhere(#[trigger] steps[i], cpu)
    &&& exit(w, u, cpu, Exit::FlushDone, n)
}

/// The caller's own steps in a flush's run (`flush_run`) keep its pending events: `fast_call`'s,
/// from `s` to `t`, and `FlushDone`'s, from `w` to `u`. Only the steps in between change them,
/// and those keep the caller's flush, with its reps (`system::keeps_wait`).
pub proof fn lemma_flush_events(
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
        flush_run(s, t, steps, w, u, cpu, input, m, n),
    ensures
        ({
            let v = s.running(cpu);
            &&& t.running(cpu) == v
            &&& w.running(cpu) == v
            &&& keeps_wait(t, w, cpu)
            &&& t.vp(v).events == s.vp(v).events
            &&& u.vp(v).events == w.vp(v).events
        }),
{
    lemma_own_step(s, t, cpu, Exit::FastCall { input }, m);
    lemma_regs_only_stays(s, t, cpu);
    lemma_next(s, t, Step::Exit { cpu, exit: Exit::FastCall { input }, info: m });
    lemma_runs_stay(t, steps, w, cpu);
    lemma_stays_trans(s, t, w, cpu);
    lemma_flush_done(w, u, cpu, n);
}

/// What a flush's run (`flush_run`) of a child does to the caller's registers. `fast_call` keeps
/// them, and in stage A so do the steps in between (`system::keeps_wait`). `FlushDone` then returns
/// from the call with success, and with the reps of the call that the caller made.
pub proof fn lemma_flush_returns(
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
        flush_run(s, t, steps, w, u, cpu, input, m, n),
        s.running(cpu).partition != ROOT,
        child_call(s.vp(s.running(cpu)).regs, input) is Flush,
    ensures
        ({
            let v = s.running(cpu);
            let reps = child_call(s.vp(v).regs, input)->Flush_reps;
            &&& !s.partitions[v.partition].apic ==> w.vp(v).regs == s.vp(v).regs
            &&& u.vp(v).regs == fast_return(w.vp(v).regs, status::SUCCESS.0 as nat, reps, n)
        }),
{
    lemma_flush_events(s, t, steps, w, u, cpu, input, m, n);
}

/// A stage A VP's run that serves a child's flush, as `exited` says (`child::Exited::served`),
/// from a state `s` whose VP on CPU `cpu` the model holds as the view of the record that the exit
/// left, whatever its registers, run state and window request, is the model's flush (`flush_run`),
/// to `u`, where the record's registers are the ones that `FlushDone` gives: `u` holds the VP as the
/// record's view with `u`'s pending events, which the VP's slot keeps, running. The yield that may
/// end the run then leaves the VP as that view (`exit::to_root`), which the backend reports as `y`.
pub proof fn lemma_flushed_a<B: ControlBlock>(
    s: State,
    t: State,
    steps: Seq<Step>,
    w: State,
    u: State,
    cpu: CpuId,
    input: Option<Seq<u8>>,
    m: Report,
    n: Report,
    exited: Exited<B>,
    y: Report,
)
    requires
        flush_run(s, t, steps, w, u, cpu, input, m, n),
        exited.served(),
        s.running(cpu).partition != ROOT,
        ({
            let vp = s.vp(s.running(cpu));
            vp == Vp { run: vp.run, window: vp.window, regs: vp.regs, ..exited.ran.view(vp.events) }
        }),
        ({
            let v = s.running(cpu);
            exited.rec.view(u.vp(v).events).regs == u.vp(v).regs
        }),
    ensures
        ({
            let v = s.running(cpu);
            let vp = s.vp(v);
            let events = u.vp(v).events;
            &&& u.vp(v) == Vp { run: vp.run, window: vp.window, ..exited.rec.view(events) }
            &&& to_root(u, cpu, Exit::Yield, y).vp(v) == exited.rec.view(events)
        }),
{
    lemma_flush_steps(s, t, steps, w, u, cpu, input, m, n);
    lemma_answered_a(s, u, cpu, exited, y);
}

/// A stage B VP's run that serves a child's flush, as `exited` says (`child::Exited::served`), from
/// a state `s` whose VP on CPU `cpu` the model holds, but for its registers and pending events,
/// with APIC side `l` and the PIC's vector `pic` in its run page, as the record that the exit left
/// has it (`stage_b::side::models`), is the model's flush (`flush_run`), to `u`, where the record's
/// model's registers are the ones that `FlushDone` gives, and its pending events are the ones that
/// the steps in between leave at the wait's end, in `w`: `u` holds the VP as the record's model with
/// the same side and vector, running. The yield that may end the run then leaves the VP as that
/// model (`exit::to_root`), which the backend reports as `y`. `l` and `pic` are the side and the
/// vector once the side took the deliveries that reached the VP during the wait.
pub proof fn lemma_flushed_b<B: ControlBlock>(
    s: State,
    t: State,
    steps: Seq<Step>,
    w: State,
    u: State,
    cpu: CpuId,
    input: Option<Seq<u8>>,
    m: Report,
    n: Report,
    exited: Exited<B>,
    l: LocalView,
    pic: Option<u8>,
    y: Report,
)
    requires
        flush_run(s, t, steps, w, u, cpu, input, m, n),
        exited.served(),
        s.running(cpu).partition != ROOT,
        ({
            let vp = s.vp(s.running(cpu));
            let x = exited.ran.view_b(l, pic);
            models(Vp { regs: x.regs, events: x.events, ..vp }, exited.ran, l, pic)
        }),
        exited.rec.view_b(l, pic).regs == u.vp(s.running(cpu)).regs,
        exited.rec.view_b(l, pic).events == w.vp(s.running(cpu)).events,
    ensures
        models(u.vp(s.running(cpu)), exited.rec, l, pic),
        to_root(u, cpu, Exit::Yield, y).vp(s.running(cpu)) == exited.rec.view_b(l, pic),
{
    lemma_flush_steps(s, t, steps, w, u, cpu, input, m, n);
    lemma_flush_events(s, t, steps, w, u, cpu, input, m, n);
    lemma_answered_b(s, u, cpu, exited, l, pic, y);
}

} // verus!
