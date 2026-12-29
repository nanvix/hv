// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-spec's steps for an entry's plan, the VP's run to its exit, an event that goes back to a stage A VP's
//! slot, and hv's own returns (`super`).

use vstd::prelude::*;

use hv_spec::exit::{Exit, ExitInfo as Report, can_take, inject, outranks, refusable, to_root};
use hv_spec::prim::{ROOT, VpRef};
use hv_spec::state::{Event, State, Vp};
use hv_spec::system::proofs::lemma_next;
use hv_spec::system::{Step as SpecStep, next};
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::event::spec::{after_inject, delivers, without_pic};

use super::spec::{Leg, at, ended, holds, runs_child, sound, vmms, worked};
use crate::apic::plan::spec::fresh;
use crate::child::steps::{Phase, Point, Step, yielded};
use crate::child::{Late, concluded, replanned, requeued};
use crate::directory::events::spec::vectors;
use crate::record::Record;
use crate::switch::refused::lemma_refused_a;
use crate::switch::stage_b::inject::lemma_queued;
use crate::switch::unplanned::{lemma_late_a, lemma_replanned_view_a, lemma_unplanned_a};

verus! {

/// Every step of hv-spec's keeps its invariant.
pub(super) proof fn lemma_sound(s: State, t: State, step: SpecStep)
    requires
        sound(s),
        next(s, t, step),
    ensures
        sound(t),
{
    reveal(sound);
    lemma_next(s, t, step);
}

/// None of the events that a stage A plan read is the PIC's: they're all the VMM's.
proof fn lemma_vmms<B: ControlBlock>(l: Late<B>)
    requires
        l.ok_a(),
    ensures
        without_pic(l.planned_a.words.events),
{
    reveal(Late::ok_a);
}

/// Where a plan took an event fresh, hv-spec's `Inject` comes at the write that took it, where the VP has the
/// events that the write found in its slot (`Leg::at_take`): the snapshot's, and others, all the VMM's, none
/// of which the VP can take that goes first, as hv looked again after the write (`child::Planned::ok`). So the
/// `Inject` may come there (`Leg::since`).
proof fn lemma_since<B: ControlBlock>(leg: Leg<B>, l: Late<B>)
    requires
        leg.step is Planned && leg.step->Planned_0 == l,
        l.ok_a(),
        holds(leg.s, leg.v, l.planned_a.rec),
        leg.at_take(),
    ensures
        leg.since(),
{
    reveal(Late::ok_a);
    let (x, a) = (leg.s.vp(leg.v), l.planned_a);
    if let Some((found, _)) = a.taken {
        let view = a.rec.view(found.value().events);
        assert forall|f: Event| #[trigger]
            x.events.contains(f) && !a.words.events.contains(f) implies f.source is Vmm && !(
        can_take(x.regs, x.activity, f) && outranks(f, vmms(a.inject->Some_0))) by {
            assert(hv_spec::exit::delivers(false, view, f));
        }
    }
}

/// hv-spec has a step for a plan: `Inject` of the event that the plan took fresh, or none
/// (`switch::unplanned::lemma_late_a`), also where other events came in since hv read the slot, none of which
/// goes first (`Leg::since`).
proof fn lemma_plan_steps<B: ControlBlock>(leg: Leg<B>, l: Late<B>)
    requires
        leg.step is Planned && leg.step->Planned_0 == l,
        leg.starts(),
        leg.given(),
        !leg.from.rec.apic,
    ensures
        exists|t: State| #[trigger] leg.takes(t),
{
    let (s, cpu, v, a) = (leg.s, leg.cpu, leg.v, l.planned_a);
    let (x, i) = (s.vp(v), fresh(a.redo, a.inject));
    let read = s.with_vp(v, Vp { events: a.words.events, ..x });
    assert(l.ok_a() && runs_child(s, cpu, v, false) && holds(s, v, a.rec) && leg.at_take()) by {
        reveal(at);
        reveal(Leg::given);
        reveal(Late::of);
    }
    lemma_since(leg, l);
    lemma_vmms(l);
    let e = lemma_late_a(read, cpu, l, arbitrary());
    let t = if i is Some {
        after_inject(s, cpu, e)
    } else {
        s
    };
    assert(leg.injects(s, t, i, false)) by {
        if let Some(i) = i {
            assert(inject(read, after_inject(read, cpu, e), cpu, e));
            assert(e.vector == vmms(i).vector);
            assert forall|f: Event| #[trigger]
                x.events.contains(f) && !a.words.events.contains(f) && can_take(
                    x.regs,
                    x.activity,
                    f,
                ) implies !outranks(f, e) by {
                assert(!outranks(f, vmms(i)));
            }
            assert(next(s, t, SpecStep::Inject { cpu, event: e }));
        }
    }
    assert(leg.takes(t)) by {
        reveal(Leg::takes);
    }
}

/// Where hv-spec's step for a plan leads to `t`, it leads to the plan's injection as the VP's pending
/// interruption: `Inject`, whichever event delivers the injection (`stage_b::inject::lemma_queued`),
/// or no step for a plan that took nothing fresh. The VP keeps its other events.
proof fn lemma_plan_leads<B: ControlBlock>(leg: Leg<B>, l: Late<B>, t: State)
    requires
        leg.step is Planned && leg.step->Planned_0 == l,
        leg.starts(),
        leg.given(),
        !leg.from.rec.apic,
        leg.takes(t),
    ensures
        leg.leads(t),
{
    reveal(at);
    reveal(Leg::given);
    reveal(Leg::takes);
    reveal(Late::of);
    reveal(Late::ok_a);
    let (s, cpu, v, a) = (leg.s, leg.cpu, leg.v, l.planned_a);
    match fresh(a.redo, a.inject) {
        Some(i) => {
            let e = choose|e: Event|
                {
                    &&& #[trigger] next(s, t, SpecStep::Inject { cpu, event: e })
                    &&& delivers(i, e)
                    &&& (e.source is Pic) == false
                };
            lemma_sound(s, t, SpecStep::Inject { cpu, event: e });
            if let Injection::Interrupt { vector } = i {
                assert(vectors(a.words.words).contains(vector as nat));
            }
            let queued = Record { redo: Some(i), redo_pic: false, ..a.rec };
            lemma_queued(a.rec, a.rec.limits.features, i, e);
            assert(holds(t, v, queued));
            assert(t.vp(v).events =~= s.vp(v).events.remove(vmms(i)));
            lemma_replanned_view_a(queued, l.rec, t.vp(v).events);
        },
        None => lemma_replanned_view_a(a.rec, l.rec, t.vp(v).events),
    }
}

/// An entry's plan (`lemma_plan_steps`, `lemma_plan_leads`).
pub(super) proof fn lemma_planned<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        !leg.from.rec.apic,
        leg.step is Planned,
    ensures
        leg.goes(),
{
    let l = leg.step->Planned_0;
    lemma_plan_steps(leg, l);
    assert forall|t: State| #[trigger] leg.takes(t) implies leg.leads(t) by {
        lemma_plan_leads(leg, l, t);
    }
}

/// hv takes the event that a stage A VP's plan injects fresh from the slot in one write, at which hv-spec's
/// `Inject` comes (`Leg::at_take`): what the write leaves in the slot is what the `Inject` leaves the VP
/// (`Leg::leaves`). The same event, asserted again before the write, joins the first in both, and leaves with
/// it; one that goes first is none that the write found (`lemma_since`).
pub proof fn lemma_taken<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.step is Planned,
        leg.step.ok(leg.from, leg.to),
        !leg.from.rec.apic,
        leg.at_take(),
    ensures
        ({
            let a = leg.step->Planned_0.planned_a;
            &&& a.taken is Some == fresh(a.redo, a.inject) is Some
            &&& a.taken matches Some((_, left)) ==> left.value().events == leg.leaves()
        }),
{
    reveal(Late::of);
    reveal(Late::ok_a);
}

/// The slot's write with which hv gives an event back to a stage A VP (`child::Given::ok`) leaves there what
/// hv-spec's `Untake` leaves the VP (`Leg::leaves`), if the slot had the VP's events before.
pub proof fn lemma_gave<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.step is Given,
        leg.step.ok(leg.from, leg.to),
        leg.step->Given_0.found.value().events == leg.s.vp(leg.v).events,
    ensures
        leg.step->Given_0.left.value().events == leg.leaves(),
{
}

/// An event that goes back to a stage A VP's slot: hv-spec's `Untake` of the VMM's event, which changes
/// nothing else.
pub(super) proof fn lemma_given<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        !leg.from.rec.apic,
        leg.step is Given,
    ensures
        leg.goes(),
{
    reveal(at);
    reveal(Leg::given);
    reveal(Leg::takes);
    let e = vmms(leg.step->Given_0.injection);
    let x = leg.s.vp(leg.v);
    let end = leg.s.with_vp(leg.v, Vp { events: x.events.insert(e), ..x });
    let step = SpecStep::Untake { cpu: leg.cpu, event: e };
    assert(next(leg.s, end, step));
    lemma_sound(leg.s, end, step);
    assert forall|rec: Record<B>| holds(leg.s, leg.v, rec) implies #[trigger] holds(
        end,
        leg.v,
        rec,
    ) by {}
    lemma_ended_over(leg.s, end, leg.v, leg.from, leg.to);
    assert(leg.takes(end));
}

/// A VP's run to its exit, whose `Run` is the exit's, hv's questions of where the exit goes, and the
/// end of an exit's handling in stage A: no step.
pub(super) proof fn lemma_no_step<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.step is Ran || leg.step is Asked || leg.step is PicBack && !leg.from.rec.apic,
    ensures
        leg.goes(),
{
    reveal(at);
    reveal(Leg::given);
    reveal(Leg::takes);
    assert(leg.takes(leg.s));
    if leg.step is PicBack || leg.step is Asked {
        lemma_ended_over(leg.s, leg.s, leg.v, leg.from, leg.to);
    }
}

/// A step that keeps the VP's record and hv's work at its exit, from point `from` to `to`, and leads
/// from `s` to `t`, which holds the VP as each record that `s` holds it as, keeps what `at` says of
/// the registers that the exit's end leaves (`worked`).
pub(super) proof fn lemma_ended_over<B: ControlBlock>(
    s: State,
    t: State,
    v: VpRef,
    from: Point<B>,
    to: Point<B>,
)
    requires
        worked(from) ==> forall|rec: Record<B>| #[trigger] ended(from, rec) ==> holds(s, v, rec),
        to.rec == from.rec,
        from.phase matches Phase::Exited { info, held, carried, did }
            && to.phase matches Phase::Exited { info: i, held: h, carried: c, did: d } && i == info
            && h == held && c == carried && d.own == did.own,
        forall|rec: Record<B>|
            rec.apic == from.rec.apic && holds(s, v, rec) ==> #[trigger] holds(t, v, rec),
    ensures
        worked(to) ==> forall|rec: Record<B>| #[trigger] ended(to, rec) ==> holds(t, v, rec),
{
    assert forall|rec: Record<B>| worked(to) && #[trigger] ended(to, rec) implies holds(
        t,
        v,
        rec,
    ) by {
        assert(ended(from, rec));
        assert(rec.apic == from.rec.apic) by {
            reveal(concluded);
        }
    }
}

/// Where hv returns the CPU to the root on its own, or after its checks refused the entry, hv-spec holds
/// the VP as the record that the run returns does, whatever its run state and its request for the
/// interrupt window: with the entry's injection as its delivery to redo, if hv planned one that ran
/// nothing.
proof fn lemma_kept<B: ControlBlock>(leg: Leg<B>)
    requires
        at(leg.s, leg.cpu, leg.v, leg.from),
        !leg.from.rec.apic,
        yielded(leg.from, leg.to),
    ensures
        runs_child(leg.s, leg.cpu, leg.v, false),
        holds(leg.s, leg.v, leg.to.rec),
{
    reveal(at);
    reveal(replanned);
    let rec = match leg.from.phase {
        Phase::Planned { plan, carried, .. } => requeued(
            leg.from.rec,
            plan.inject,
            carried is Some,
        ),
        _ => leg.from.rec,
    };
    lemma_replanned_view_a(rec, leg.to.rec, leg.s.vp(leg.v).events);
}

/// hv-spec's yield leads to the root (`exit::to_root`).
pub(super) proof fn lemma_yield<B: ControlBlock>(leg: Leg<B>, t: State, m: Report)
    requires
        leg.s.cpus.contains_key(leg.cpu),
        leg.s.running(leg.cpu).partition != ROOT,
    ensures
        leg.exits(leg.s, t, Exit::Yield, m) == (t == to_root(leg.s, leg.cpu, Exit::Yield, m)),
{
    reveal(Leg::exits);
}

/// hv-spec's exit for a refused entry leads to the root, too, where hv may refuse the VP.
pub(super) proof fn lemma_refusal<B: ControlBlock>(leg: Leg<B>, t: State, m: Report)
    requires
        leg.s.cpus.contains_key(leg.cpu),
        leg.s.running(leg.cpu).partition != ROOT,
        refusable(leg.s, leg.s.running(leg.cpu)),
    ensures
        leg.exits(leg.s, t, Exit::EntryRefused, m) == (t == to_root(
            leg.s,
            leg.cpu,
            Exit::EntryRefused,
            m,
        )),
{
    reveal(Leg::exits);
}

/// hv's own return: hv-spec's `Exit::Yield`, which leaves the VP as the record that the run returns
/// (`lemma_kept`, `unplanned::lemma_unplanned_a`).
pub(super) proof fn lemma_yielded<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        !leg.from.rec.apic,
        leg.step is Yield,
    ensures
        leg.goes(),
{
    let (s, cpu, first) = (leg.s, leg.cpu, arbitrary());
    lemma_kept(leg);
    assert(leg.side is None) by {
        reveal(Leg::given);
    }
    assert forall|t: State| #[trigger] leg.takes(t) implies leg.leads(t) by {
        let m = choose|m: Report| #[trigger] leg.exits(s, t, Exit::Yield, m);
        assert(leg.exits(s, t, Exit::Yield, m)) by {
            reveal(Leg::takes);
        }
        lemma_yield(leg, t, m);
        lemma_unplanned_a(s, cpu, leg.to.rec, m);
    }
    let t = to_root(s, cpu, Exit::Yield, first);
    lemma_yield(leg, t, first);
    assert(leg.takes(t)) by {
        reveal(Leg::takes);
    }
}

/// hv's return where its checks refused the entry: hv-spec's `Exit::EntryRefused`, which leaves the VP
/// as the record that the run returns (`lemma_kept`, `refused::lemma_refused_a`).
pub(super) proof fn lemma_refused<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        !leg.from.rec.apic,
        leg.step is Refused,
    ensures
        leg.goes(),
{
    let (s, cpu, first) = (leg.s, leg.cpu, arbitrary());
    lemma_kept(leg);
    assert(leg.side is None && refusable(s, leg.v)) by {
        reveal(Leg::given);
    }
    assert forall|t: State| #[trigger] leg.takes(t) implies leg.leads(t) by {
        let m = choose|m: Report| #[trigger] leg.exits(s, t, Exit::EntryRefused, m);
        assert(leg.exits(s, t, Exit::EntryRefused, m)) by {
            reveal(Leg::takes);
        }
        lemma_refusal(leg, t, m);
        lemma_refused_a(s, cpu, leg.to.rec, m);
    }
    let t = to_root(s, cpu, Exit::EntryRefused, first);
    lemma_refusal(leg, t, first);
    assert(leg.takes(t)) by {
        reveal(Leg::takes);
    }
}

} // verus!
