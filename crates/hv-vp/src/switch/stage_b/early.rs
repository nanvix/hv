// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's run that ends before its entry, because hvdrv's timer would miss the vLAPIC's
//! deadline (`apic::timer::rearms`), is hv-spec's `Exit::Yield` right after the plan hold's last
//! write: the injection of what the plan took fresh (`super::inject`), or the stutter of a plan
//! that took nothing (`lemma_early_b`). hv returns the CPU to the root on its own, before any entry,
//! and the model's yield keeps the VP's registers as the injection left them, with the event that
//! it took waiting there as the delivery to redo (hv-spec's `exit::injected`), and the side that
//! the hold wrote as the VP's vLAPIC, pending events and activity (`super::side::models_apic`). That
//! hv's record holds the same delivery to redo, the plan's injection, is the run's refinement's
//! (#2231), which defines `injected`.

use vstd::prelude::*;

use hv_spec::exit::{Exit, ExitInfo, exit, inject, to_root};
use hv_spec::prim::{CpuId, ROOT};
use hv_spec::state::{Event, RunState, State, Vp};
use hv_virt::block::ControlBlock;
use hv_virt::event::spec::after_inject;

use super::inject::lemma_inject_b;
use super::side::{models, models_apic};
use crate::apic::plan::spec::fresh;
use crate::child::PlannedB;

verus! {

/// A stage B VP's run that ends before the entry that `planned` planned (`child::PlannedB::ok`),
/// from a state `s` whose VP on CPU `cpu` the model holds with the APIC side that the plan read
/// (`models`), is hv-spec's `Exit::Yield`, with any report `info`, right after the plan hold's
/// write: the injection of the event `e` that the plan took fresh (`lemma_inject_b`), or nothing
/// for a stutter. The yield leaves the VP idle, with the registers that the injection left, and
/// with the side that the hold wrote as its vLAPIC, pending events and activity (`models_apic`),
/// with no PIC vector left if the plan took the PIC's.
pub proof fn lemma_early_b<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    planned: PlannedB<B>,
    info: ExitInfo,
) -> (e: Event)
    requires
        planned.ok(),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        s.partitions[s.running(cpu).partition].apic,
        models(s.vp(s.running(cpu)), planned.rec, planned.before, planned.pic),
    ensures
        ({
            let v = s.running(cpu);
            let left = if planned.from {
                None
            } else {
                planned.pic
            };
            let t = if fresh(planned.redo, planned.plan.inject) is Some {
                after_inject(s, cpu, e)
            } else {
                s
            };
            &&& fresh(planned.redo, planned.plan.inject) is Some ==> inject(s, t, cpu, e)
            &&& exit(t, to_root(t, cpu, Exit::Yield, info), cpu, Exit::Yield, info)
            &&& to_root(t, cpu, Exit::Yield, info).vp(v) == (Vp {
                run: RunState::Idle,
                window: false,
                ..t.vp(v)
            })
            &&& models_apic(
                to_root(t, cpu, Exit::Yield, info).vp(v),
                planned.rec,
                planned.after,
                left,
            )
        }),
{
    let e = lemma_inject_b(s, cpu, planned);
    let v = s.running(cpu);
    let t = if fresh(planned.redo, planned.plan.inject) is Some {
        after_inject(s, cpu, e)
    } else {
        s
    };
    assert(t.cpus == s.cpus && t.running(cpu) == v);
    let u = to_root(t, cpu, Exit::Yield, info);
    assert(u.vp(v) == (Vp { run: RunState::Idle, window: false, ..t.vp(v) }));
    e
}

} // verus!
