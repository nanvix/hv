// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's run that returns the CPU to the root before it planned an entry (`child::unplanned`) is
//! hv-spec's `exit::to_root` for `Exit::Yield`, hv's own return, which keeps the VP's registers
//! (T7). The run returns so for something that hv owes the root on that CPU (`Host::reopen`),
//! another VP's TLB flush (`HeldBus::is_stale`), a partition that's closing (`Host::refresh`), or a
//! stage B VP whose plan finds no APIC side, a VP that isn't active there, or a latched INIT or
//! SIPI (`child::plan_b`), and at one of its two bounds (`child::at_bound`). It then leaves the
//! record and the run page's PIC vector as its iteration found them: as the run's start, or the
//! last exit's handling, left them. So the record holds the VP as the yield leaves it: its view in
//! stage A (`lemma_unplanned_a`), and in stage B its model with that APIC side and vector
//! (`lemma_unplanned_b`), its PIC mark included. A stage A VP's run that ends at an entry that ran
//! nothing, refused or gated, leaves its record as the yield leaves the VP right after the
//! injection of what the plan took fresh (`lemma_late_a`), as a stage B VP's does
//! (`stage_b::early::lemma_late_b`). Where hv's checks refused the entry, the return itself
//! is hv-spec's `Exit::EntryRefused`, which leaves the VP the same way (`super::refused`).

use vstd::prelude::*;

use hv_spec::exit::{Exit, ExitInfo as Report, exit, inject, to_root};
use hv_spec::prim::{CpuId, ROOT};
use hv_spec::state::{Event, RunState, State, Vp};
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::event::proofs::lemma_plan_injects_first;
use hv_virt::event::spec::{after_inject, delivers, without_pic};

use crate::apic::history::LocalView;
use crate::apic::plan::spec::fresh;
use crate::child::{Late, replanned};
use crate::directory::events::spec::vectors;
use crate::record::Record;
use crate::switch::stage_b::inject::lemma_queued;
use crate::switch::stage_b::side::models;
use crate::vps::regs::proofs::lemma_origin_pic;
use crate::vps::regs::spec::held;

verus! {

/// A stage A VP's run that returns the CPU to the root before it planned an entry, with record
/// `rec` as its iteration found it (`child::unplanned`), from a state `s` whose VP on CPU `cpu` the
/// model holds as the record's view, whatever its run state and window request, is hv-spec's
/// `Exit::Yield`, with any report `m`: it leaves the VP as the record's view.
pub proof fn lemma_unplanned_a<B: ControlBlock>(s: State, cpu: CpuId, rec: Record<B>, m: Report)
    requires
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        ({
            let vp = s.vp(s.running(cpu));
            vp == Vp { run: vp.run, window: vp.window, ..rec.view(vp.events) }
        }),
    ensures
        ({
            let v = s.running(cpu);
            &&& exit(s, to_root(s, cpu, Exit::Yield, m), cpu, Exit::Yield, m)
            &&& to_root(s, cpu, Exit::Yield, m).vp(v) == rec.view(s.vp(v).events)
        }),
{
    let v = s.running(cpu);
    let u = to_root(s, cpu, Exit::Yield, m);
    assert(u.vp(v) == Vp { run: RunState::Idle, window: false, ..s.vp(v) });
}

/// A stage B VP's run that returns the CPU to the root before it planned an entry, with record
/// `rec` and the run page's PIC vector `pic` as its iteration found them (`child::unplanned`), from
/// a state `s` whose VP on CPU `cpu` the model holds with APIC side `l` and that vector
/// (`stage_b::side::models`), is hv-spec's `Exit::Yield`, with any report `m`: it leaves the VP as
/// the record's model with that side and vector (`Record::view_b`), whose PIC origin is the
/// record's PIC mark.
pub proof fn lemma_unplanned_b<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    rec: Record<B>,
    l: LocalView,
    pic: Option<u8>,
    m: Report,
)
    requires
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        models(s.vp(s.running(cpu)), rec, l, pic),
    ensures
        ({
            let v = s.running(cpu);
            &&& exit(s, to_root(s, cpu, Exit::Yield, m), cpu, Exit::Yield, m)
            &&& to_root(s, cpu, Exit::Yield, m).vp(v) == rec.view_b(l, pic)
        }),
{
    let v = s.running(cpu);
    let u = to_root(s, cpu, Exit::Yield, m);
    assert(u.vp(v) == Vp { run: RunState::Idle, window: false, ..s.vp(v) });
}

/// Records that differ only in a control block whose guest took another plan and TSC offset
/// (`child::replanned`), and in their PIC mark, hold the same stage A VP: the VP's view reads none
/// of those (`vps::regs::spec::origin`).
pub(super) proof fn lemma_replanned_view_a<B: ControlBlock>(
    a: Record<B>,
    b: Record<B>,
    events: Set<Event>,
)
    requires
        !a.apic,
        b == (Record { block: b.block, redo_pic: b.redo_pic, ..a }),
        replanned(a.block.guest(), b.block.guest()),
    ensures
        b.view(events) == a.view(events),
{
    reveal(replanned);
    lemma_origin_pic(a);
    lemma_origin_pic(b);
    assert(held(b, a.limits.features) =~= held(a, a.limits.features));
}

/// A stage A VP's run that ends before the entry that it planned ran anything, refused or gated,
/// as `late` says (`child::Late::ok_a`), from a state `s` whose VP on CPU `cpu` the model holds as
/// the planned record's view, whatever its run state and window request, is hv-spec's
/// `Exit::Yield`, with any report `info`, right after the injection of the event `e` that the plan
/// took fresh (hv-virt's `lemma_plan_injects_first`), or after nothing for a redelivery or a plan
/// that took nothing. The fresh injection rests on the links of T5's stage A plan: the slot's
/// ghost events are the model VP's pending events, and none of them is the PIC's. The record that
/// the run leaves holds the VP as the yield leaves it, its view: the event waits as the delivery
/// to redo, as hv-spec's `exit::injected` queues it (`stage_b::inject::lemma_queued`).
pub proof fn lemma_late_a<B: ControlBlock>(s: State, cpu: CpuId, late: Late<B>, info: Report) -> (e:
    Event)
    requires
        late.ok_a(),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        !s.partitions[s.running(cpu).partition].apic,
        ({
            let (vp, a) = (s.vp(s.running(cpu)), late.planned_a);
            &&& vp == Vp { run: vp.run, window: vp.window, ..a.rec.view(vp.events) }
            &&& vp.events == a.words.events
            &&& without_pic(vp.events)
        }),
    ensures
        ({
            let (v, a) = (s.running(cpu), late.planned_a);
            let t = if fresh(a.redo, a.inject) is Some {
                after_inject(s, cpu, e)
            } else {
                s
            };
            &&& fresh(a.redo, a.inject) matches Some(i) ==> inject(s, t, cpu, e) && delivers(i, e)
            &&& exit(t, to_root(t, cpu, Exit::Yield, info), cpu, Exit::Yield, info)
            &&& to_root(t, cpu, Exit::Yield, info).vp(v) == late.rec.view(t.vp(v).events)
        }),
{
    reveal(Late::ok_a);
    let a = late.planned_a;
    let (v, rec, f) = (s.running(cpu), a.rec, a.rec.limits.features);
    let e = lemma_plan_injects_first(
        s,
        cpu,
        a.nmi,
        vectors(a.words.words),
        a.interrupt,
        rec.cr8,
        a.state,
        a.debug,
    );
    let t = if fresh(a.redo, a.inject) is Some {
        after_inject(s, cpu, e)
    } else {
        s
    };
    // The record as the plan left it, before an entry that ran nothing took its block and PIC mark.
    let planned = match fresh(a.redo, a.inject) {
        Some(i) => Record { redo: Some(i), redo_pic: false, ..rec },
        None => rec,
    };
    lemma_replanned_view_a(planned, late.rec, t.vp(v).events);
    if let Some(i) = fresh(a.redo, a.inject) {
        if let Injection::Interrupt { vector } = i {
            assert(vectors(a.words.words).contains(vector as nat));
        }
        lemma_queued(rec, f, i, e);
        let z = t.vp(v);
        assert(z == Vp { run: z.run, window: z.window, ..planned.view(z.events) });
    }
    lemma_unplanned_a(t, cpu, late.rec, info);
    e
}

} // verus!
