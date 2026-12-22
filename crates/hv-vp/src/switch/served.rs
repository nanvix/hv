// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's run that serves an exit itself (`child::serves_itself`), and then runs the VP again or
//! yields as hv's own return, takes hv-spec's `exit::handled` step, and, where the run then yields
//! the CPU to the root, `exit::to_root` for `Exit::Yield` (hv-virt's `exit::spec::yielded`) (T7).
//! `handled` changes only the VP's registers, by `exit::handled_effect`, which hv-spec leaves
//! opaque: this file takes as its premise that the record's registers are the ones that it gives
//! (#2232). The run keeps what the record's view holds besides the registers
//! (`child::Exited::served`), so the record holds the VP as `handled` leaves it, running, and as
//! `to_root` leaves it after the yield, which keeps the registers: its view in stage A
//! (`lemma_served_a`), and in stage B its model with the APIC side and the run page's PIC vector as
//! the handling leaves them (`lemma_served_b`). The handling can change both: it gives back the
//! deliveries that a raised or reflected exception displaced, which restores a displaced PIC vector
//! to the run page (`child::Pic::handled`). So, as for the forwarded exits (`super::exited`), the
//! side and the vector are the ones after those deliveries' `Untake` steps (`stage_b::untake`),
//! which come first.

use vstd::prelude::*;

use hv_spec::exit::{Exit, ExitInfo as Report, handled, to_root};
use hv_spec::prim::{CpuId, ROOT};
use hv_spec::state::{RunState, State, Vp};
use hv_virt::block::ControlBlock;

use crate::apic::history::LocalView;
use crate::child::Exited;
use crate::switch::stage_b::side::models;

verus! {

/// A stage A VP's run that serves exit `x` itself, as `exited` says (`child::Exited::served`), from
/// a state `s` whose VP on CPU `cpu` the model holds as the view of the record that the exit left,
/// whatever its registers, run state and window request, is hv-spec's `exit::handled` step for
/// `x`, which the backend reports as `m`, where the record's registers are the ones that the step
/// gives: it leaves the VP as the record's view, running. The yield that may end the run then
/// leaves the VP as the record's view (`exit::to_root`).
pub proof fn lemma_served_a<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    exited: Exited<B>,
    x: Exit,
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
        ({
            let v = s.running(cpu);
            exited.rec.view(s.vp(v).events).regs == handled(s, v, x, m).vp(v).regs
        }),
    ensures
        ({
            let v = s.running(cpu);
            let vp = s.vp(v);
            let u = handled(s, v, x, m);
            &&& u.vp(v) == Vp { run: vp.run, window: vp.window, ..exited.rec.view(vp.events) }
            &&& to_root(u, cpu, Exit::Yield, m).vp(v) == exited.rec.view(vp.events)
        }),
{
    let v = s.running(cpu);
    let vp = s.vp(v);
    reveal(Exited::served);
    let u = handled(s, v, x, m);
    assert(u.vp(v) == Vp { run: vp.run, window: vp.window, ..exited.rec.view(vp.events) });
    assert(u.running(cpu) == v);
    let w = to_root(u, cpu, Exit::Yield, m);
    assert(w.vp(v) == Vp { run: RunState::Idle, window: false, ..u.vp(v) });
}

/// A stage B VP's run that serves exit `x` itself, as `exited` says (`child::Exited::served`), from
/// a state `s` whose VP on CPU `cpu` the model holds, but for its registers, with APIC side `l` and
/// the PIC's vector `pic` in its run page, as the record that the exit left has it
/// (`stage_b::side::models`), is hv-spec's `exit::handled` step for `x`, which the backend reports
/// as `m`, where the record's model's registers are the ones that the step gives: it leaves the VP
/// as the record's model with the same side and vector, running. `l` and `pic` are the side and the
/// vector once the handling's displaced deliveries took their `Untake` steps (`stage_b::untake`).
/// The yield that may end the run then leaves the VP as that model (`exit::to_root`).
pub proof fn lemma_served_b<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    exited: Exited<B>,
    l: LocalView,
    pic: Option<u8>,
    x: Exit,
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
        ({
            let v = s.running(cpu);
            exited.rec.view_b(l, pic).regs == handled(s, v, x, m).vp(v).regs
        }),
    ensures
        ({
            let v = s.running(cpu);
            let u = handled(s, v, x, m);
            &&& models(u.vp(v), exited.rec, l, pic)
            &&& to_root(u, cpu, Exit::Yield, m).vp(v) == exited.rec.view_b(l, pic)
        }),
{
    let v = s.running(cpu);
    let vp = s.vp(v);
    reveal(Exited::served);
    let u = handled(s, v, x, m);
    assert(u.vp(v) == Vp { run: vp.run, window: vp.window, ..exited.rec.view_b(l, pic) });
    assert(u.running(cpu) == v);
    let w = to_root(u, cpu, Exit::Yield, m);
    assert(w.vp(v) == Vp { run: RunState::Idle, window: false, ..u.vp(v) });
}

} // verus!
