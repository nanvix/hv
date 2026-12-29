// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-spec's steps for a stage B VP's plan, for an event that goes back, for a hold that only looks
//! whether the vLAPIC claims a page, for hv's own returns, and for an entry that hv refused (`super`).

use vstd::prelude::*;

use hv_spec::abi::apic::{isr_regs, vlapic_names};
use hv_spec::exit::{
    Exit, ExitInfo as Report, exit, expired, injected, refusable, to_root, untaken, untaken_regs,
};
use hv_spec::prim::CpuId;
use hv_spec::state::proofs::lemma_running;
use hv_spec::state::{Event, IrqSource, RunState, State, Vp};
use hv_spec::system::{Step as SpecStep, next};
use hv_virt::block::ControlBlock;
use hv_virt::event::spec::{after_inject, delivers};

use super::super::planned::{lemma_ended_over, lemma_refusal, lemma_sound, lemma_yield};
use super::super::side::{lemma_modeled, lemma_models, lemma_reads};
use super::super::spec::{Leg, at, holds, runs_child, sided, sound};
use crate::apic::history::LocalView;
use crate::apic::plan::spec::{fresh, tied_view};
use crate::apic::regs::spec::side_regs;
use crate::apic::untake::proofs::lemma_untake_tied;
use crate::child::steps::{Phase, Step, yielded};
use crate::child::{Late, PlannedB, pic_from, replanned, requeued, spec_is_pic};
use crate::record::Record;
use crate::switch::refused::lemma_refused_b;
use crate::switch::stage_b::early::{lemma_late_b, lemma_replanned_view};
use crate::switch::stage_b::expire::lemma_expire_b;
use crate::switch::stage_b::side::{lemma_vlapic_regs_wf, models};
use crate::switch::stage_b::untake::lemma_undispatched;
use crate::switch::unplanned::lemma_unplanned_b;

verus! {

/// hv-spec's `Inject` of either of two events of the same slot leads to the same state.
proof fn lemma_inject_alike(m: State, cpu: CpuId, a: Event, b: Event)
    requires
        a.vector == b.vector,
        (a.source is Pic) == (b.source is Pic),
    ensures
        after_inject(m, cpu, a) == after_inject(m, cpu, b),
{
    reveal(injected);
    let events = m.vp(m.running(cpu)).events;
    assert(untaken(events, a) =~= untaken(events, b));
}

/// Where a hold found the timer due (`same` is false), hv-spec's `Expire` leads from `s` to the state
/// that holds the VP with the side that the expiry left (`stage_b::expire::lemma_expire_b`), and to no
/// other.
pub(super) proof fn lemma_expires<B: ControlBlock>(
    leg: Leg<B>,
    s: State,
    rec: Record<B>,
    start: LocalView,
    after: LocalView,
    pic: Option<u8>,
    same: bool,
    now: crate::apic::timer::Now,
) -> (m: State)
    requires
        runs_child(s, leg.cpu, leg.v, true),
        models(s.vp(leg.v), rec, start, pic),
        tied_view(start),
        crate::apic::plan::spec::vlapic_regs_wf(start),
        same ==> after == start,
        !same ==> crate::apic::plan::spec::expires(start, leg.v, now, after),
    ensures
        leg.expires(s, m, same, after),
        forall|n: State| #[trigger] leg.expires(s, n, same, after) ==> n == m,
        runs_child(m, leg.cpu, leg.v, true),
        models(m.vp(leg.v), rec, after, pic),
        m.vp(leg.v).window == s.vp(leg.v).window,
{
    if same {
        s
    } else {
        let v = leg.v;
        assert(s.has_vp(v)) by {
            reveal(sound);
            lemma_running(s, leg.cpu);
        }
        lemma_vlapic_regs_wf(start);
        lemma_expire_b(s, v, rec, start, after, pic, now);
        let (apic, deadline, count) = (after.apic, after.deadline, after.count);
        let m = s.with_vp(v, expired(s.vp(v), v, apic, deadline, count));
        lemma_sound(s, m, SpecStep::Expire { vp: v, apic, deadline, count });
        m
    }
}

/// Where hv-spec's steps for a plan lead, they leave the VP's side as the plan's hold wrote it, and the
/// plan's injection as the VP's pending interruption (`stage_b::early::lemma_late_b`): from `m`, where
/// a due timer expired, to `t`.
proof fn lemma_plan_leads<B: ControlBlock>(leg: Leg<B>, l: Late<B>, m: State, t: State)
    requires
        leg.step is Planned && leg.step->Planned_0 == l,
        leg.starts(),
        leg.from.rec.apic,
        l.ok(),
        runs_child(m, leg.cpu, leg.v, true),
        models(m.vp(leg.v), l.planned.rec, l.planned.before, l.planned.pic),
        leg.injects(m, t, fresh(l.planned.redo, l.planned.plan.inject), l.planned.from),
    ensures
        leg.leads(t),
        sided(t.vp(leg.v), l.planned.after, leg.to.left),
{
    reveal(at);
    reveal(Late::ok);
    reveal(Late::of);
    reveal(PlannedB::moved);
    reveal(pic_from);
    let (cpu, v, p) = (leg.cpu, leg.v, l.planned);
    let i = fresh(p.redo, p.plan.inject);
    let first = lemma_late_b(m, cpu, l, arbitrary());
    if let Some(j) = i {
        let e = choose|e: Event|
            {
                &&& #[trigger] next(m, t, SpecStep::Inject { cpu, event: e })
                &&& delivers(j, e)
                &&& (e.source is Pic) == p.from
            };
        lemma_inject_alike(m, cpu, e, first);
        lemma_sound(m, t, SpecStep::Inject { cpu, event: e });
    }
    let end = to_root(t, cpu, Exit::Yield, arbitrary());
    assert(end.vp(v) == Vp { run: RunState::Idle, window: false, ..t.vp(v) });
    lemma_modeled(t, v, l.rec, p.after, l.left);
}

/// A stage B VP's plan: `Expire`, if the timer was due, and `Inject` of the event that the plan took
/// fresh, if any.
pub(in crate::switch::follows) proof fn lemma_planned<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        leg.step is Planned,
    ensures
        leg.goes(),
{
    let l = leg.step->Planned_0;
    let (s, cpu, v, p) = (leg.s, leg.cpu, leg.v, l.planned);
    let i = fresh(p.redo, p.plan.inject);
    assert(l.ok() && p.vp == v && holds(s, v, p.rec) && sided(s.vp(v), p.start, p.pic)
        && runs_child(s, cpu, v, true)) by {
        reveal(at);
        reveal(Leg::given);
        reveal(Late::of);
    }
    assert(p.ok()) by {
        reveal(Late::ok);
    }
    lemma_models(s, v, p.rec, p.start, p.pic);
    let m = lemma_expires(leg, s, p.rec, p.start, p.before, p.pic, p.same, p.now->Some_0);
    let e = lemma_late_b(m, cpu, l, arbitrary());
    let end = if i is Some {
        after_inject(m, cpu, e)
    } else {
        m
    };
    assert(leg.injects(m, end, i, p.from)) by {
        if i is Some {
            assert(next(m, end, SpecStep::Inject { cpu, event: e }));
        }
    }
    lemma_plan_leads(leg, l, m, end);
    assert(leg.takes(end)) by {
        reveal(Leg::takes);
    }
    assert forall|t: State| #[trigger] leg.takes(t) implies leg.leads(t) by {
        assert(leg.injects(m, t, i, p.from)) by {
            reveal(Leg::takes);
        }
        lemma_plan_leads(leg, l, m, t);
    }
}

/// An event that goes back to the VP's side: hv-spec's `Untake`, which leaves the side that the hold
/// wrote, as `stage_b::untake::lemma_untake_b` has it.
pub(in crate::switch::follows) proof fn lemma_untaken<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        leg.step is Untaken,
    ensures
        leg.goes(),
{
    reveal(at);
    reveal(Leg::given);
    reveal(Leg::takes);
    let u = leg.step->Untaken_0;
    let (s, v, x, e) = (leg.s, leg.v, leg.s.vp(leg.v), u.event);
    let (f, l) = (u.found.value()->Some_0, u.left.value()->Some_0);
    let (empty, n) = (Map::<nat, int>::empty(), vlapic_names());
    let y = Vp { regs: untaken_regs(true, x, e), events: x.events.insert(e), ..x };
    let end = s.with_vp(v, y);
    lemma_vlapic_regs_wf(f);
    lemma_reads(x, f, leg.from.left);
    lemma_untake_tied(f, e);
    if e.vector != 2 && e.vector < 256 {
        let isr = isr_regs(f.apic.ints.isr.update(e.vector as int, false));
        lemma_undispatched(empty, f, l, e.vector as u8);
        assert(x.regs.union_prefer_right(isr).restrict(n) =~= x.regs.restrict(n).union_prefer_right(
            isr,
        ).restrict(n));
        assert(side_regs(empty, f).union_prefer_right(isr).restrict(n) =~= side_regs(
            empty,
            f,
        ).restrict(n).union_prefer_right(isr).restrict(n));
    }
    assert(y.regs.restrict(n) == side_regs(empty, l).restrict(n));
    assert(y.regs.remove_keys(n) =~= x.regs.remove_keys(n)) by {
        broadcast use vstd::set_lib::range_set_properties;

    }
    assert(sided(y, l, leg.to.left)) by {
        match leg.from.left {
            Some(p) => {
                let pic = Event { source: IrqSource::Pic, vector: p as nat };
                assert(f.events.insert(pic).insert(e) =~= f.events.insert(e).insert(pic));
            },
            None => {},
        }
    }
    let step = SpecStep::Untake { cpu: leg.cpu, event: e };
    assert(next(s, end, step));
    lemma_sound(s, end, step);
    assert forall|rec: Record<B>| rec.apic && holds(s, v, rec) implies #[trigger] holds(
        end,
        v,
        rec,
    ) by {}
    lemma_ended_over(s, end, v, leg.from, leg.to);
    assert(leg.takes(end));
}

/// The end of an exit's handling: hv-spec's `Untake` of the PIC's event, where the handling displaced
/// it and the run page takes it back, or no step (`stage_b::untake::lemma_pic_back_b`).
pub(in crate::switch::follows) proof fn lemma_pic_back<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        leg.step is PicBack,
    ensures
        leg.goes(),
{
    reveal(at);
    reveal(Leg::given);
    reveal(Leg::takes);
    reveal(spec_is_pic);
    let b = leg.step->PicBack_0;
    let (s, v, x, l) = (leg.s, leg.v, leg.s.vp(leg.v), leg.side->Some_0);
    if b.displaced() && (b.left is None || b.left == b.carried) {
        let e = Event { source: IrqSource::Pic, vector: b.carried->Some_0 as nat };
        let end = s.with_vp(v, Vp { events: x.events.insert(e), ..x });
        let step = SpecStep::Untake { cpu: leg.cpu, event: e };
        assert(x.events.insert(e) =~= l.events.insert(e));
        assert(next(s, end, step));
        lemma_sound(s, end, step);
        assert forall|rec: Record<B>| rec.apic && holds(s, v, rec) implies #[trigger] holds(
            end,
            v,
            rec,
        ) by {}
        lemma_ended_over(s, end, v, leg.from, leg.to);
        assert(leg.takes(end));
    } else {
        lemma_ended_over(s, s, v, leg.from, leg.to);
        assert(leg.takes(s));
    }
}

/// A hold that only looks whether the vLAPIC claims the page at which the VP faulted: no step.
pub(in crate::switch::follows) proof fn lemma_probed<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        leg.step is Probed,
    ensures
        leg.goes(),
{
    assert forall|t: State| #[trigger] leg.takes(t) == (t == leg.s) by {
        reveal(Leg::takes);
    }
    assert(leg.takes(leg.s));
    assert(leg.leads(leg.s)) by {
        reveal(at);
        reveal(Leg::given);
    }
}

/// Where hv returns the CPU to the root on its own, or after its checks refused the entry, hv-spec holds
/// the VP as the record that the run returns does (`requeued`), with the APIC side and the run page's
/// PIC vector as they were.
proof fn lemma_kept<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        yielded(leg.from, leg.to),
    ensures
        runs_child(leg.s, leg.cpu, leg.v, true),
        leg.side matches Some(l) && models(leg.s.vp(leg.v), leg.to.rec, l, leg.from.left),
{
    let (s, cpu, v) = (leg.s, leg.cpu, leg.v);
    let (l, pic) = (leg.side->Some_0, leg.from.left);
    let rec = match leg.from.phase {
        Phase::Planned { plan, carried, .. } => requeued(
            leg.from.rec,
            plan.inject,
            carried is Some,
        ),
        _ => leg.from.rec,
    };
    assert(runs_child(s, cpu, v, true) && holds(s, v, rec) && leg.side is Some && sided(
        s.vp(v),
        l,
        pic,
    )) by {
        reveal(at);
        reveal(Leg::given);
    }
    lemma_models(s, v, rec, l, pic);
    assert(replanned(rec.block.guest(), leg.to.rec.block.guest())) by {
        reveal(replanned);
    }
    lemma_replanned_view(rec, leg.to.rec, l, pic);
}

/// hv's own return (`lemma_kept`, `unplanned::lemma_unplanned_b`).
pub(in crate::switch::follows) proof fn lemma_yielded<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        leg.step is Yield,
    ensures
        leg.goes(),
{
    let (s, cpu, first) = (leg.s, leg.cpu, arbitrary());
    let (l, pic) = (leg.side->Some_0, leg.from.left);
    lemma_kept(leg);
    assert forall|t: State| #[trigger] leg.takes(t) implies leg.leads(t) by {
        let m = choose|m: Report| #[trigger] leg.exits(s, t, Exit::Yield, m);
        assert(leg.exits(s, t, Exit::Yield, m)) by {
            reveal(Leg::takes);
        }
        lemma_yield(leg, t, m);
        lemma_unplanned_b(s, cpu, leg.to.rec, l, pic, m);
    }
    let t = to_root(s, cpu, Exit::Yield, first);
    lemma_yield(leg, t, first);
    assert(leg.takes(t)) by {
        reveal(Leg::takes);
    }
}

/// hv's return where its checks refused the entry (`lemma_kept`, `refused::lemma_refused_b`).
pub(in crate::switch::follows) proof fn lemma_refused<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        leg.step is Refused,
    ensures
        leg.goes(),
{
    let (s, cpu, first) = (leg.s, leg.cpu, arbitrary());
    let (l, pic) = (leg.side->Some_0, leg.from.left);
    lemma_kept(leg);
    assert(refusable(s, leg.v)) by {
        reveal(Leg::given);
    }
    assert forall|t: State| #[trigger] leg.takes(t) implies leg.leads(t) by {
        let m = choose|m: Report| #[trigger] leg.exits(s, t, Exit::EntryRefused, m);
        assert(leg.exits(s, t, Exit::EntryRefused, m)) by {
            reveal(Leg::takes);
        }
        lemma_refusal(leg, t, m);
        lemma_refused_b(s, cpu, leg.to.rec, l, pic, m);
    }
    let t = to_root(s, cpu, Exit::EntryRefused, first);
    lemma_refusal(leg, t, first);
    assert(leg.takes(t)) by {
        reveal(Leg::takes);
    }
}

} // verus!
