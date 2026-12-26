// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's run where an exception that hv reflects shuts the VP down (`Reflection::Shutdown`: a
//! #DF, or a #MC on top of a #MC, in the delivery that the exit cut short) takes two of hv-spec's
//! steps for the one exit, as hv-virt's `exit::spec::yielded` does (T7): the exception's
//! `exit::handled`, and then `exit::to_root` for `Exit::TripleFault`, with a report of its own that
//! cuts nothing short (`uncut`), so that `exit::saved` keeps the registers that `handled` left. hv
//! clears the record's delivery to redo, sets the guest's activity to a shutdown, and keeps what
//! the record's view holds besides the VP's registers and activity (`child::Exited::reflected`).
//! `handled` changes only the VP's registers, by `exit::handled_effect`, which for a child's
//! exception exit is hv-spec's `reflect::reflected`: where the exit's report decodes as the
//! exception (hv-virt's `Exit::described`, which `Processor::enter` ensures of its report),
//! those are the record's registers, with no pending interruption and no PIC origin
//! (`reflect_exit::lemma_shutdown_regs`). So the record holds the VP as the two steps leave it,
//! shut down: its view in
//! stage A (`lemma_reflected_a`), and in stage B its model with the APIC side and the run page's
//! PIC vector after the `Untake` step of the delivery that the entry held back
//! (`lemma_reflected_b`).
//!
//! Where hv injects the exception instead (`Reflection::Inject`, `child::Exited::injected`), the
//! run takes `exit::handled` alone, and `reflect_exit::lemma_injected_regs` proves the record's
//! registers the ones that `reflect::reflected` gives, which is `served`'s premise for the exit:
//! of its view in stage A (`lemma_injected_a`), and of its model in stage B (`lemma_injected_b`).

use vstd::prelude::*;

use hv_spec::exit::{
    Exit, ExitInfo as Report, cut_short, exit, handled, handled_effect, saved, to_root,
};
use hv_spec::prim::{CpuId, ROOT};
use hv_spec::state::{Activity, RunState, State, Vp};
use hv_virt::block::ControlBlock;
use vstd::arithmetic::power2::{lemma_pow2_pos, pow2};

use crate::apic::history::LocalView;
use crate::child::Exited;
use crate::switch::reflect_exit::{lemma_injected_regs, lemma_shutdown_regs};
use crate::switch::stage_b::side::models;

verus! {

/// Report `m` with no delivery that the exit cut short: the triple fault's, whose exit is the
/// reflected exception's, which `exit::handled` already took.
pub open spec fn uncut(m: Report) -> Report {
    Report { idt_vectoring_info: 0, idt_vectoring_error_code: 0, ..m }
}

/// A report with no delivery that the exit cut short (`uncut`) cuts none short, so `exit::saved`
/// keeps the registers of any exit but a HLT.
pub proof fn lemma_uncut(x: Exit, regs: hv_spec::prim::Regs, m: Report)
    requires
        !(x is Hlt),
    ensures
        cut_short(uncut(m)) == 0,
        saved(x, regs, uncut(m)) == regs,
{
    lemma_pow2_pos(31);
    let p = pow2(31);
    assert(0nat / p == 0) by (nonlinear_arith)
        requires
            p > 0,
    ;
    reveal(saved);
}

/// A stage A VP's run where an exception that hv reflects shuts the VP down, as `exited` says
/// (`child::Exited::reflected`), where the backend reports the exit as `m` (`ExitInfo::reports` and
/// `Exit::described`), from a state `s` whose VP on CPU `cpu` the model holds as the view of
/// the record that the VP ran with, whatever its run state and window request: the exception's
/// `exit::handled`, for hv-spec's `Exit::Local`, and then the triple fault's `exit::to_root` with a
/// report that cuts nothing short (`uncut`), leave the VP as the view of the record that the exit
/// left, shut down.
pub proof fn lemma_reflected_a<B: ControlBlock>(s: State, cpu: CpuId, exited: Exited<B>, m: Report)
    requires
        exited.reflected(),
        exited.info.reports(m),
        exited.info.exit.described(m),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        ({
            let vp = s.vp(s.running(cpu));
            vp == Vp { run: vp.run, window: vp.window, ..exited.ran.view(vp.events) }
        }),
    ensures
        ({
            let v = s.running(cpu);
            let u = handled(s, v, Exit::Local, m);
            let n = uncut(m);
            &&& exit(u, to_root(u, cpu, Exit::TripleFault, n), cpu, Exit::TripleFault, n)
            &&& to_root(u, cpu, Exit::TripleFault, n).vp(v) == exited.rec.view(s.vp(v).events)
        }),
{
    let v = s.running(cpu);
    let u = handled(s, v, Exit::Local, m);
    let n = uncut(m);
    reveal(Exited::reflected);
    lemma_shutdown_regs(exited.ran, exited.rec, exited.info, m, arbitrary(), None);
    reveal(crate::child::reflected_off);
    reveal(handled_effect);
    assert(u.vp(v).regs == exited.rec.view(s.vp(v).events).regs);
    lemma_uncut(Exit::TripleFault, u.vp(v).regs, m);
    assert(u.running(cpu) == v);
    assert(exited.rec.view(s.vp(v).events).activity == Activity::Shutdown);
    let w = to_root(u, cpu, Exit::TripleFault, n);
    assert(w.vp(v) == Vp {
        run: RunState::Idle,
        window: false,
        activity: Activity::Shutdown,
        ..u.vp(v)
    });
}

/// A stage B VP's run where an exception that hv reflects shuts the VP down, as `exited` says
/// (`child::Exited::reflected`), where the backend reports the exit as `m` (`ExitInfo::reports` and
/// `Exit::described`), from a state `s` whose VP on CPU `cpu` the model holds as the record
/// that the VP ran with has it, with APIC side `l` and the PIC's vector `pic` in its run page
/// (`stage_b::side::models`): the exception's `exit::handled`, for hv-spec's `Exit::Local`, and
/// then the triple fault's `exit::to_root` with a report that cuts nothing short (`uncut`), leave
/// the VP as the model of the record that the exit left with that side and vector, shut down. `l`
/// and `pic` are the side and the vector once the delivery that the entry held back took its
/// `Untake` step (`stage_b::untake`).
pub proof fn lemma_reflected_b<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    exited: Exited<B>,
    l: LocalView,
    pic: Option<u8>,
    m: Report,
)
    requires
        exited.reflected(),
        exited.info.reports(m),
        exited.info.exit.described(m),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        models(s.vp(s.running(cpu)), exited.ran, l, pic),
    ensures
        ({
            let v = s.running(cpu);
            let u = handled(s, v, Exit::Local, m);
            let n = uncut(m);
            &&& exit(u, to_root(u, cpu, Exit::TripleFault, n), cpu, Exit::TripleFault, n)
            &&& to_root(u, cpu, Exit::TripleFault, n).vp(v) == (Vp {
                activity: Activity::Shutdown,
                ..exited.rec.view_b(l, pic)
            })
        }),
{
    let v = s.running(cpu);
    let u = handled(s, v, Exit::Local, m);
    let n = uncut(m);
    reveal(Exited::reflected);
    lemma_shutdown_regs(exited.ran, exited.rec, exited.info, m, l, pic);
    reveal(crate::child::reflected_off);
    reveal(handled_effect);
    assert(u.vp(v).regs == exited.rec.view_b(l, pic).regs);
    lemma_uncut(Exit::TripleFault, u.vp(v).regs, m);
    assert(u.running(cpu) == v);
    let w = to_root(u, cpu, Exit::TripleFault, n);
    assert(w.vp(v) == Vp {
        run: RunState::Idle,
        window: false,
        activity: Activity::Shutdown,
        ..u.vp(v)
    });
}

/// A stage A VP's run where hv injects an exception that it reflects, as `exited` says
/// (`child::Exited::injected`), where the backend reports the exit as `m` (`ExitInfo::reports` and
/// `Exit::described`), from a state `s` whose VP on CPU `cpu` has the registers of the view
/// of the record that the VP ran with: the exception's `exit::handled`, for hv-spec's
/// `Exit::Local`, gives the registers of the view of the record that the exit left, which is
/// `served::lemma_served_a`'s premise.
pub proof fn lemma_injected_a<B: ControlBlock>(s: State, cpu: CpuId, exited: Exited<B>, m: Report)
    requires
        exited.injected(),
        exited.info.reports(m),
        exited.info.exit.described(m),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        ({
            let vp = s.vp(s.running(cpu));
            vp.regs == exited.ran.view(vp.events).regs
        }),
    ensures
        ({
            let v = s.running(cpu);
            exited.rec.view(s.vp(v).events).regs == handled(s, v, Exit::Local, m).vp(v).regs
        }),
{
    reveal(Exited::injected);
    reveal(crate::child::reflected_on);
    lemma_injected_regs(exited.ran, exited.rec, exited.info, m, arbitrary(), None);
    reveal(handled_effect);
}

/// A stage B VP's run where hv injects an exception that it reflects, as `exited` says
/// (`child::Exited::injected`), where the backend reports the exit as `m` (`ExitInfo::reports` and
/// `Exit::described`), from a state `s` whose VP on CPU `cpu` has the registers of the model
/// of the record that the VP ran with, with APIC side `l` and the PIC's vector `pic`: the
/// exception's `exit::handled`, for hv-spec's `Exit::Local`, gives the registers of the model of
/// the record that the exit left with that side and vector, which is `served::lemma_served_b`'s
/// premise.
pub proof fn lemma_injected_b<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    exited: Exited<B>,
    l: LocalView,
    pic: Option<u8>,
    m: Report,
)
    requires
        exited.injected(),
        exited.info.reports(m),
        exited.info.exit.described(m),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        s.vp(s.running(cpu)).regs == exited.ran.view_b(l, pic).regs,
    ensures
        ({
            let v = s.running(cpu);
            exited.rec.view_b(l, pic).regs == handled(s, v, Exit::Local, m).vp(v).regs
        }),
{
    reveal(Exited::injected);
    reveal(crate::child::reflected_on);
    lemma_injected_regs(exited.ran, exited.rec, exited.info, m, l, pic);
    reveal(handled_effect);
}

} // verus!
