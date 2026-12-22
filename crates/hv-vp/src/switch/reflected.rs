// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's run where an exception that hv reflects shuts the VP down (`Reflection::Shutdown`: a
//! #DF, or a #MC on top of a #MC, in the delivery that the exit cut short) takes two of hv-spec's
//! steps for the one exit, as hv-virt's `exit::spec::yielded` does (T7): the exception's
//! `exit::handled`, and then `exit::to_root` for `Exit::TripleFault`, with a report of its own that
//! cuts nothing short (`uncut`), so that `exit::saved` keeps the registers that `handled` left. hv
//! clears the record's delivery to redo, sets the guest's activity to a shutdown, and keeps what
//! the record's view holds besides the VP's registers and activity (`child::Exited::reflected`).
//! `handled` changes only the VP's registers, by `exit::handled_effect`, which hv-spec leaves
//! opaque: as `super::served` does, this file takes as its premise that the record's registers are
//! the ones that it gives (#2232), here with no pending interruption, since the record's delivery
//! to redo is none. So the record holds the VP as the two steps leave it, shut down: its view in
//! stage A (`lemma_reflected_a`), and in stage B its model with the APIC side and the run page's
//! PIC vector after the `Untake` step of the delivery that the entry held back
//! (`lemma_reflected_b`).

use vstd::prelude::*;

use hv_spec::exit::{Exit, ExitInfo as Report, cut_short, exit, handled, saved, to_root};
use hv_spec::prim::{CpuId, ROOT};
use hv_spec::state::{Activity, RunState, State, Vp};
use hv_virt::block::ControlBlock;
use vstd::arithmetic::power2::{lemma_pow2_pos, pow2};

use crate::apic::history::LocalView;
use crate::child::Exited;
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

/// A stage A VP's run where an exception that hv reflects, exit `x`, which the backend reports as
/// `m`, shuts the VP down, as `exited` says (`child::Exited::reflected`), from a state `s` whose VP
/// on CPU `cpu` the model holds as the view of the record that the exit left, whatever its
/// registers, run state and window request, where the record's registers are the ones that
/// hv-spec's `exit::handled` gives: `handled`, and then the triple fault's `exit::to_root` with a
/// report that cuts nothing short (`uncut`), leave the VP as the record's view, shut down.
pub proof fn lemma_reflected_a<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    exited: Exited<B>,
    x: Exit,
    m: Report,
)
    requires
        exited.reflected(),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        ({
            let vp = s.vp(s.running(cpu));
            vp == Vp { run: vp.run, window: vp.window, regs: vp.regs, ..exited.ran.view(vp.events) }
        }),
        ({
            let v = s.running(cpu);
            exited.rec.view(s.vp(v).events).regs == handled(s, v, x, m).vp(v).regs
        }),
    ensures
        ({
            let v = s.running(cpu);
            let u = handled(s, v, x, m);
            let n = uncut(m);
            &&& exit(u, to_root(u, cpu, Exit::TripleFault, n), cpu, Exit::TripleFault, n)
            &&& to_root(u, cpu, Exit::TripleFault, n).vp(v) == exited.rec.view(s.vp(v).events)
        }),
{
    let v = s.running(cpu);
    let u = handled(s, v, x, m);
    let n = uncut(m);
    reveal(Exited::reflected);
    reveal(crate::child::reflected_off);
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

/// A stage B VP's run where an exception that hv reflects, exit `x`, which the backend reports as
/// `m`, shuts the VP down, as `exited` says (`child::Exited::reflected`), from a state `s` whose VP
/// on CPU `cpu` the model holds, but for its registers, with APIC side `l` and the PIC's vector
/// `pic` in its run page, as the record that the exit left has it (`stage_b::side::models`), where
/// the record's model's registers are the ones that hv-spec's `exit::handled` gives: `handled`,
/// and then the triple fault's `exit::to_root` with a report that cuts nothing short (`uncut`),
/// leave the VP as the record's model with that side and vector, shut down. `l` and `pic` are the
/// side and the vector once the delivery that the entry held back took its `Untake` step
/// (`stage_b::untake`).
pub proof fn lemma_reflected_b<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    exited: Exited<B>,
    l: LocalView,
    pic: Option<u8>,
    x: Exit,
    m: Report,
)
    requires
        exited.reflected(),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        ({
            let vp = s.vp(s.running(cpu));
            models(Vp { regs: exited.ran.view_b(l, pic).regs, ..vp }, exited.ran, l, pic)
        }),
        ({
            let v = s.running(cpu);
            exited.rec.view_b(l, pic).regs == handled(s, v, x, m).vp(v).regs
        }),
    ensures
        ({
            let v = s.running(cpu);
            let u = handled(s, v, x, m);
            let n = uncut(m);
            &&& exit(u, to_root(u, cpu, Exit::TripleFault, n), cpu, Exit::TripleFault, n)
            &&& to_root(u, cpu, Exit::TripleFault, n).vp(v) == (Vp {
                activity: Activity::Shutdown,
                ..exited.rec.view_b(l, pic)
            })
        }),
{
    let v = s.running(cpu);
    let u = handled(s, v, x, m);
    let n = uncut(m);
    reveal(Exited::reflected);
    reveal(crate::child::reflected_off);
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

} // verus!
