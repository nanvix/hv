// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-spec's steps for what a stage B VP's run does under the VP's lock (`super`): an entry's plan, an
//! event that goes back, an access to the vLAPIC, and a HLT. Each starts from the APIC side that the
//! hold found, and leaves the one that it wrote.

use vstd::prelude::*;

use hv_hwspec::lapic::mode::apic_wf;
use hv_spec::abi::apic::{isr_regs, vlapic_names};
use hv_spec::exit::{
    Exit, ExitInfo as Report, after_halt, apic_served, expired, hlt_vp, injected, to_root, untaken,
    untaken_regs,
};
use hv_spec::prim::{CpuId, ROOT};
use hv_spec::state::proofs::lemma_running;
use hv_spec::state::{Activity, Event, IrqSource, RunState, State, Vp};
use hv_spec::system::{Step as SpecStep, next};
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::event::spec::{after_inject, delivers};

use super::planned::lemma_sound;
use super::side::{lemma_held_over, lemma_modeled, lemma_models, lemma_reads};
use super::spec::{Leg, at, holds, kept, may_access, runs_child, sided, sound};
use crate::apic::access::Outcome;
use crate::apic::access::spec::{applies, side_result};
use crate::apic::halt::Halt as HvHalt;
use crate::apic::halt::spec::{decision, holds as halt_holds};
use crate::apic::history::LocalView;
use crate::apic::plan::spec::{fresh, tied_view};
use crate::apic::regs::spec::side_regs;
use crate::apic::untake::proofs::lemma_untake_tied;
use crate::child::steps::{Phase, Step};
use crate::child::{Accessed, HaltHeld, Late, PlannedB, pic_from, spec_is_pic};
use crate::record::Record;
use crate::switch::halt::{model_halt, waiting};
use crate::switch::stage_b::access::lemma_access_b;
use crate::switch::stage_b::early::lemma_late_b;
use crate::switch::stage_b::expire::lemma_expire_b;
use crate::switch::stage_b::halted::lemma_halted_b;
use crate::switch::stage_b::side::{lemma_vlapic_regs_wf, models, models_apic};
use crate::switch::stage_b::untake::lemma_undispatched;
use crate::vps::policy::spec::limits_ok;

pub mod exits;

use exits::{
    lemma_forwarded, lemma_passed, lemma_reflected, lemma_served, lemma_shut, lemma_unstated,
    lemma_yielded,
};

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
proof fn lemma_expires<B: ControlBlock>(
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
        leg.step == Step::Planned(l),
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
pub(super) proof fn lemma_planned<B: ControlBlock>(leg: Leg<B>)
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
pub(super) proof fn lemma_untaken<B: ControlBlock>(leg: Leg<B>)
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
    assert(leg.takes(end));
}

/// The end of an exit's handling: hv-spec's `Untake` of the PIC's event, where the handling displaced
/// it and the run page takes it back, or no step (`stage_b::untake::lemma_pic_back_b`).
pub(super) proof fn lemma_pic_back<B: ControlBlock>(leg: Leg<B>)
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
        assert(leg.takes(end));
    } else {
        assert(leg.takes(s));
    }
}

/// At an exit's point, a stage B VP can run to the registers that record `rec` holds, one that differs
/// from the point's only in what a run changes, and the model then holds it so (`Leg::ran`).
pub(super) proof fn lemma_runs<B: ControlBlock>(leg: Leg<B>, rec: Record<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.phase is Exited,
        rec.apic,
        leg.from.rec.apic,
        rec.table() == leg.from.rec.table(),
        rec.run_page == leg.from.rec.run_page,
    ensures
        leg.side is Some,
        leg.runs(rec),
        runs_child(leg.ran(rec), leg.cpu, leg.v, true),
        models(leg.ran(rec).vp(leg.v), rec, leg.side->Some_0, leg.from.left),
        leg.ran(rec).vp(leg.v).window == leg.s.vp(leg.v).window,
        leg.ran(rec).vp(leg.v).activity is Active,
        leg.ran(rec).platform == leg.s.platform,
        tied_view(leg.side->Some_0),
        leg.from.left matches Some(v) ==> 16 <= v,
{
    reveal(at);
    reveal(Leg::given);
    reveal(Leg::runs);
    let step = SpecStep::Run { cpu: leg.cpu, regs: leg.regs(rec) };
    assert(next(leg.s, leg.ran(rec), step));
    lemma_sound(leg.s, leg.ran(rec), step);
}

/// An access to the xAPIC page that the vLAPIC doesn't claim, which stays the VMM's: no step.
proof fn lemma_unclaimed<B: ControlBlock>(leg: Leg<B>, a: Accessed<B>)
    requires
        leg.step == Step::Accessed(a),
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        a.outcome is Unclaimed,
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

/// hv-spec's exit of the stage B VP's access `a`, whose hold left the side `l`.
pub open spec fn apic_exit<B: ControlBlock>(a: Accessed<B>, l: LocalView) -> Exit {
    Exit::Apic { op: a.op, result: side_result(a.outcome, l), tsc: a.tsc as nat }
}

/// Where hv-spec's `Exit::Apic` of access `a` leads from `b`, with the side `l` that the hold left.
pub open spec fn apic_end<B: ControlBlock>(
    a: Accessed<B>,
    l: LocalView,
    b: State,
    cpu: CpuId,
) -> State {
    let m = a.rec.block.exit_report();
    apic_served(b, cpu, apic_exit(a, l), a.op, side_result(a.outcome, l), m)
}

/// hv-spec's `Exit::Apic` of access `a` leads from `b`, where the VP ran to it, to `apic_end`, and to
/// no other state (`stage_b::access::lemma_access_b`).
proof fn lemma_access_exits<B: ControlBlock>(
    leg: Leg<B>,
    a: Accessed<B>,
    f: LocalView,
    l: LocalView,
    b: State,
)
    requires
        a.ok(),
        !(a.outcome is Unclaimed),
        a.vp == leg.v,
        a.found.value() == Some(f),
        a.left.value() == Some(l),
        a.rec == leg.from.rec,
        limits_ok(a.rec.table(), a.rec.limits),
        may_access(a, b, b.vp(leg.v).regs),
        runs_child(b, leg.cpu, leg.v, true),
        models(b.vp(leg.v), kept(leg.from), f, leg.from.left),
    ensures
        forall|t: State| #[trigger]
            leg.exits(b, t, apic_exit(a, l), a.rec.block.exit_report()) == (t == apic_end(
                a,
                l,
                b,
                leg.cpu,
            )),
        models_apic(apic_end(a, l, b, leg.cpu).vp(leg.v), kept(leg.from), l, leg.from.left),
        tied_view(l),
{
    reveal(Leg::exits);
    lemma_access_b(
        b,
        leg.cpu,
        a.rec.block.exit_report(),
        Accessed { rec: kept(leg.from), ..a },
        leg.from.left,
    );
    assert(tied_view(l)) by {
        reveal(applies);
    }
}

/// Where hv-spec's `Exit::Apic` of access `a` leads from `b` is where the access's step does, with
/// the side `l` that the hold left.
proof fn lemma_access_leads<B: ControlBlock>(
    leg: Leg<B>,
    a: Accessed<B>,
    l: LocalView,
    b: State,
    t: State,
)
    requires
        leg.step == Step::Accessed(a),
        leg.step.ok(leg.from, leg.to),
        leg.from.rec.apic,
        !(a.outcome is Unclaimed),
        a.left.value() == Some(l),
        runs_child(b, leg.cpu, leg.v, true),
        models(b.vp(leg.v), kept(leg.from), leg.side->Some_0, leg.from.left),
        b.vp(leg.v).activity is Active,
        leg.from.left matches Some(v) ==> 16 <= v,
        t == apic_end(a, l, b, leg.cpu),
        leg.exits(b, t, apic_exit(a, l), a.rec.block.exit_report()),
        models_apic(t.vp(leg.v), kept(leg.from), l, leg.from.left),
        tied_view(l),
    ensures
        leg.leads(t),
{
    reveal(at);
    let (x, m) = (apic_exit(a, l), a.rec.block.exit_report());
    lemma_held_over(kept(leg.from), l);
    assert(next(b, t, SpecStep::Exit { cpu: leg.cpu, exit: x, info: m })) by {
        reveal(Leg::exits);
    }
    lemma_sound(b, t, SpecStep::Exit { cpu: leg.cpu, exit: x, info: m });
}

/// A stage B VP's access to its vLAPIC: the VP's `Run`, and hv-spec's `Exit::Apic`, which leaves the
/// side that the hold left (`stage_b::access::lemma_access_b`), or no step for one that the vLAPIC
/// doesn't claim. What the access's completion writes of the VP's other registers is #2784's.
pub(super) proof fn lemma_accessed<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        leg.step is Accessed,
    ensures
        leg.goes(),
{
    let a = leg.step->Accessed_0;
    if a.outcome is Unclaimed {
        lemma_unclaimed(leg, a);
    } else {
        let (k, l) = (kept(leg.from), a.left.value()->Some_0);
        let b = leg.ran(k);
        let end = apic_end(a, l, b, leg.cpu);
        assert(a.vp == leg.v && a.found.value() == leg.side && may_access(a, leg.s, leg.regs(k)))
            by {
            reveal(Leg::given);
        }
        lemma_runs(leg, k);
        lemma_access_exits(leg, a, leg.side->Some_0, l, b);
        lemma_access_leads(leg, a, l, b, end);
        assert forall|t: State| #[trigger] leg.takes(t) == (t == end) by {
            reveal(Leg::takes);
        }
        assert(leg.takes(end));
    }
}

/// A stage B VP's HLT: the VP's `Run`, `Expire`, if the timer was due, and hv-spec's `StageBHlt` with
/// hv's decision (`stage_b::halted::lemma_halted_b`).
pub(super) proof fn lemma_halted<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        leg.step is Halted,
    ensures
        leg.goes(),
{
    let (h, d) = (leg.step->Halted_0, leg.step->Halted_1);
    let (cpu, v, k) = (leg.cpu, leg.v, h.kept());
    let (f, r) = (d.found.value()->Some_0, d.read.value()->Some_0);
    let (b, same) = (leg.ran(k), d.read.key() == d.found.key());
    let decided = model_halt(d.decision->Some_0);
    let x = Exit::StageBHlt { decision: decided };
    reveal(at);
    reveal(Leg::given);
    reveal(HaltHeld::ok);
    lemma_runs(leg, k);
    let m = lemma_expires(leg, b, k, f, r, leg.from.left, same, d.now);
    lemma_halted_b(m, cpu, h, r, leg.from.left, decided);
    let end = after_halt(m, cpu, decided, h.report());
    assert forall|t: State| #[trigger] leg.exits(m, t, x, h.report()) == (t == end) by {
        reveal(Leg::exits);
    }
    assert(leg.takes(end) && forall|t: State| #[trigger] leg.takes(t) ==> t == end) by {
        reveal(Leg::takes);
        assert(leg.expires(b, m, same, r) && leg.exits(m, end, x, h.report()));
    }
    assert(next(m, end, SpecStep::Exit { cpu, exit: x, info: h.report() }));
    lemma_sound(m, end, SpecStep::Exit { cpu, exit: x, info: h.report() });
    if d.decision == Some(HvHalt::Wake) {
        lemma_modeled(end, v, h.rec, d.left.value()->Some_0, leg.from.left);
    }
}

/// A hold that only looks whether the vLAPIC claims the page at which the VP faulted: no step.
pub(super) proof fn lemma_probed<B: ControlBlock>(leg: Leg<B>)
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

/// `super::lemma_goes` for a stage B VP's step but its run to an exit.
pub(super) proof fn lemma_goes<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        !(leg.step is Ran),
    ensures
        leg.goes(),
{
    hide(Leg::starts);
    hide(Leg::goes);
    match leg.step {
        Step::Planned(_) => lemma_planned(leg),
        Step::Untaken(_) => lemma_untaken(leg),
        Step::PicBack(_) => lemma_pic_back(leg),
        Step::Probed(_) => lemma_probed(leg),
        Step::Accessed(_) => lemma_accessed(leg),
        Step::Halted(..) => lemma_halted(leg),
        Step::Passed(_) => lemma_passed(leg),
        Step::Forwarded(..) => lemma_forwarded(leg),
        Step::Shut(_) => lemma_shut(leg),
        Step::Reflected(_) => lemma_reflected(leg),
        Step::Served(_) => lemma_served(leg),
        Step::Unstated(..) => lemma_unstated(leg),
        Step::Yield(_) => lemma_yielded(leg),
        Step::Ran | Step::Halt(_) => {
            reveal(Leg::given);
        },
    }
}

} // verus!
