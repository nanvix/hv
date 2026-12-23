// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's run that returns the CPU to the root after an exit that shuts the VP down
//! (`child::shuts`: a triple fault, or an exit that hv doesn't support, which hv-virt's
//! `model_exit` maps to the same step) is hv-spec's `exit::to_root` for `Exit::TripleFault` (T7).
//! hv keeps the delivery that the exit cut short as its delivery to redo (`child::keep`), as for
//! the exits that it forwards (`super::exited`), and sets the guest's activity to a shutdown, and
//! changes nothing else (`child::Exited::shut`). The model saves the same delivery as the VP's
//! pending interruption and shuts the VP down. So the record holds the VP as `to_root` leaves it:
//! its view in stage A (`lemma_shut_a`), and in stage B its model with the APIC side and the run
//! page's PIC vector that the run leaves, shut down, since a stage B VP's activity is its record's
//! once the record's is a shutdown (`vps::regs::spec::refreshed_b`; `lemma_shut_b`).

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::apic::vlapic_names;
use hv_spec::abi::reg;
use hv_spec::exit::{Exit, to_root};
use hv_spec::prim::{CpuId, ROOT};
use hv_spec::state::{Activity, RunState, State, Vp};
use hv_virt::block::ControlBlock;

use super::exited::{lemma_held_saved, lemma_saved_same, reports};
use crate::apic::history::LocalView;
use crate::child::Exited;
use crate::switch::stage_b::side::models;

verus! {

/// A stage A VP's run that returns the CPU to the root after an exit that shuts the VP down, as
/// `exited` says (`child::Exited::shut`), from a state `s` whose VP on CPU `cpu` the model holds as
/// the record's view, whatever its activity, run state and window request, is hv-spec's
/// `exit::to_root` for a triple fault, which the backend reports as `exited.report()`: it leaves
/// the VP as the record's view, shut down.
pub proof fn lemma_shut_a<B: ControlBlock>(s: State, cpu: CpuId, exited: Exited<B>)
    requires
        exited.shut(),
        reports(exited.info, exited.report()),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        ({
            let vp = s.vp(s.running(cpu));
            vp == Vp {
                run: vp.run,
                window: vp.window,
                activity: vp.activity,
                ..exited.rec.view(vp.events)
            }
        }),
    ensures
        ({
            let v = s.running(cpu);
            to_root(s, cpu, Exit::TripleFault, exited.report()).vp(v) == exited.rec.view(
                s.vp(v).events,
            )
        }),
{
    let (v, m) = (s.running(cpu), exited.report());
    reveal(Exited::shut);
    lemma_held_saved(exited.rec, exited.info, exited.held, m);
    lemma_saved_same(Exit::TripleFault, s.vp(v).regs, m);
    assert(exited.rec.view(s.vp(v).events).activity == Activity::Shutdown);
    let u = to_root(s, cpu, Exit::TripleFault, m);
    assert(u.vp(v) == Vp {
        run: RunState::Idle,
        window: false,
        activity: Activity::Shutdown,
        ..s.vp(v)
    });
}

/// A stage B VP's run that returns the CPU to the root after an exit that shuts the VP down, as
/// `exited` says (`child::Exited::shut`), from a state `s` whose VP on CPU `cpu` the model holds
/// with APIC side `l` and the PIC's vector `pic` in its run page (`stage_b::side::models`), is
/// hv-spec's `exit::to_root` for a triple fault, which the backend reports as `exited.report()`: it
/// leaves the VP as the record's model with that side and vector (`Record::view_b`), shut down. The
/// pending interruption and its PIC origin, which `exit::saved` writes, are none of the vLAPIC's
/// names, so they're the record's.
pub proof fn lemma_shut_b<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    exited: Exited<B>,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        exited.shut(),
        reports(exited.info, exited.report()),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        models(s.vp(s.running(cpu)), exited.rec, l, pic),
    ensures
        to_root(s, cpu, Exit::TripleFault, exited.report()).vp(s.running(cpu)) == (Vp {
            activity: Activity::Shutdown,
            ..exited.rec.view_b(l, pic)
        }),
{
    broadcast use vstd::set_lib::range_set_properties;

    let (v, m) = (s.running(cpu), exited.report());
    let (pending, origin) = (
        reg(name::PENDING_INTERRUPTION),
        reg(name::PENDING_INTERRUPTION_ORIGIN),
    );
    reveal(Exited::shut);
    lemma_held_saved(exited.rec, exited.info, exited.held, m);
    assert(!vlapic_names().contains(pending));
    assert(!vlapic_names().contains(origin));
    let regs = s.vp(v).regs;
    assert(regs.contains_key(pending) && regs.contains_key(origin));
    lemma_saved_same(Exit::TripleFault, regs, m);
    let u = to_root(s, cpu, Exit::TripleFault, m);
    assert(u.vp(v) == Vp {
        run: RunState::Idle,
        window: false,
        activity: Activity::Shutdown,
        ..s.vp(v)
    });
}

} // verus!
