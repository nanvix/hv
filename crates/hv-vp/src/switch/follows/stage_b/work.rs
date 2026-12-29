// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-spec's steps for hv's own work at a stage B VP's exit, which it does under the VP's lock
//! (`child::steps::Own`): an access to the vLAPIC, and a HLT (`super`). Each starts from the APIC side
//! that the hold found, and leaves the one that it wrote.

use vstd::prelude::*;

use hv_spec::exit::{Exit, after_halt, apic_served, exit};
use hv_spec::prim::CpuId;
use hv_spec::state::State;
use hv_spec::system::{Step as SpecStep, next, stays};
use hv_virt::block::ControlBlock;

use super::super::planned::lemma_sound;
use super::super::side::{lemma_held_over, lemma_modeled, lemma_models};
use super::super::spec::{Leg, at, ended, holds, kept, may_access, runs_child, worked};
use super::planned::lemma_expires;
use super::regs::{lemma_access_ended, lemma_ended_kept};
use crate::apic::access::spec::{applies, side_result};
use crate::apic::halt::Halt as HvHalt;
use crate::apic::halt::spec::decision;
use crate::apic::history::LocalView;
use crate::apic::plan::spec::tied_view;
use crate::child::steps::Step;
use crate::child::{Accessed, HaltHeld, Handled, concluded};
use crate::record::Record;
use crate::switch::halt::model_halt;
use crate::switch::stage_b::access::lemma_access_b;
use crate::switch::stage_b::halted::lemma_finished_hlt_b;
use crate::switch::stage_b::side::{models, models_apic};
use crate::vps::policy::spec::limits_ok;

verus! {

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

/// Access `a` is as `Accessed::ok` says for the record that the exit leaves before hv handles it, too
/// (`kept`): the two differ only in the delivery to redo.
proof fn lemma_access_kept<B: ControlBlock>(leg: Leg<B>, a: Accessed<B>)
    requires
        a.ok(),
        a.rec == leg.from.rec,
    ensures
        (Accessed { rec: kept(leg.from), ..a }).ok(),
{
}

/// hv-spec's `Exit::Apic` of access `a` leads from `b` to `apic_end` alone.
proof fn lemma_access_end<B: ControlBlock>(
    leg: Leg<B>,
    a: Accessed<B>,
    l: LocalView,
    b: State,
    t: State,
)
    requires
        leg.exits(b, t, apic_exit(a, l), a.rec.block.exit_report()),
    ensures
        t == apic_end(a, l, b, leg.cpu),
{
    reveal(Leg::exits);
}

/// hv-spec has `Exit::Apic` of access `a` from `b`, where the VP ran to it, and it leaves the VP the
/// side that the hold left (`stage_b::access::lemma_access_b`).
proof fn lemma_access_takes<B: ControlBlock>(
    leg: Leg<B>,
    a: Accessed<B>,
    f: LocalView,
    l: LocalView,
    b: State,
)
    requires
        (Accessed { rec: kept(leg.from), ..a }).ok(),
        !(a.outcome is Unclaimed),
        a.vp == leg.v,
        a.found.value() == Some(f),
        a.left.value() == Some(l),
        a.rec == leg.from.rec,
        limits_ok(a.rec.table(), a.rec.limits),
        a.named(),
        may_access(a, b),
        runs_child(b, leg.cpu, leg.v, true),
        models(b.vp(leg.v), kept(leg.from), f, leg.from.left),
    ensures
        leg.exits(b, apic_end(a, l, b, leg.cpu), apic_exit(a, l), a.rec.block.exit_report()),
        models_apic(apic_end(a, l, b, leg.cpu).vp(leg.v), kept(leg.from), l, leg.from.left),
{
    let k = Accessed { rec: kept(leg.from), ..a };
    lemma_access_b(b, leg.cpu, a.rec.block.exit_report(), k, leg.from.left);
    assert(leg.exits(b, apic_end(a, l, b, leg.cpu), apic_exit(a, l), a.rec.block.exit_report()))
        by {
        reveal(Leg::exits);
    }
}

/// hv-spec's `Exit::Apic` of access `a` leads from `b`, where the VP ran to it, to `apic_end`, and to
/// no other state.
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
        a.named(),
        may_access(a, b),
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
    lemma_access_kept(leg, a);
    lemma_access_takes(leg, a, f, l, b);
    assert forall|t: State| #[trigger]
        leg.exits(b, t, apic_exit(a, l), a.rec.block.exit_report()) implies t == apic_end(
        a,
        l,
        b,
        leg.cpu,
    ) by {
        lemma_access_end(leg, a, l, b, t);
    }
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
        forall|rec: Record<B>| #[trigger] ended(leg.to, rec) ==> holds(t, leg.v, rec),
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
    if leg.ends() {
        assert(ended(leg.to, kept(leg.to))) by {
            reveal(concluded);
        }
        lemma_models(t, leg.v, kept(leg.to), l, leg.to.left);
    }
}

/// A stage B VP's access to its vLAPIC: the VP's `Run`, and hv-spec's `Exit::Apic`, which leaves the
/// side that the hold left (`stage_b::access::lemma_access_b`), or no step for one that the vLAPIC
/// doesn't claim. hv-spec's VP then has the registers that the exit's end leaves
/// (`regs::lemma_access_ended`), and where an EOI broadcast ends the run, so does the idle VP.
pub(in crate::switch::follows) proof fn lemma_accessed<B: ControlBlock>(leg: Leg<B>)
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
        assert(a.vp == leg.v && a.found.value() == leg.side && may_access(a, leg.s)) by {
            reveal(Leg::given);
        }
        lemma_runs(leg, k);
        lemma_access_exits(leg, a, leg.side->Some_0, l, b);
        assert forall|rec: Record<B>| #[trigger] ended(leg.to, rec) implies holds(
            end,
            leg.v,
            rec,
        ) by {
            lemma_access_ended(leg, a, end, rec);
        }
        lemma_access_leads(leg, a, l, b, end);
        assert forall|t: State| #[trigger] leg.takes(t) == (t == end) by {
            reveal(Leg::takes);
        }
        assert(leg.takes(end));
    }
}

/// A stage B VP's HLT: the VP's `Run`, `Expire`, if the timer was due, and hv-spec's `StageBHlt` with
/// hv's decision. It leaves the VP as the end of the exit has it, whether the VP runs on or sleeps
/// (`stage_b::halted::lemma_finished_hlt_b`).
pub(in crate::switch::follows) proof fn lemma_halted<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        leg.step is Halted,
    ensures
        leg.goes(),
{
    let (h, d) = (leg.step->Halted_0, leg.step->Halted_1);
    let (cpu, v, k, rec) = (leg.cpu, leg.v, kept(leg.from), kept(leg.to));
    let (f, r) = (d.found.value()->Some_0, d.read.value()->Some_0);
    let (b, same) = (leg.ran(k), d.read.key() == d.found.key());
    let decided = model_halt(d.decision->Some_0);
    let x = Exit::StageBHlt { decision: decided };
    reveal(at);
    reveal(Leg::given);
    reveal(HaltHeld::ok);
    assert(k == Record { redo_pic: rec.redo_pic, ..h.kept() });
    assert(concluded(
        h.rec,
        Record { redo_pic: h.rec.redo_pic, ..rec },
        h.info,
        h.held,
        Handled::Done,
    )) by {
        reveal(concluded);
    }
    lemma_runs(leg, k);
    let m = lemma_expires(leg, b, k, f, r, leg.from.left, same, d.now);
    lemma_finished_hlt_b(m, cpu, h, rec, r, leg.from.left, decided);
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
        lemma_modeled(end, v, rec, d.left.value()->Some_0, leg.from.left);
        assert forall|r: Record<B>| worked(leg.to) && #[trigger] ended(leg.to, r) implies holds(
            end,
            v,
            r,
        ) by {
            lemma_ended_kept(leg.to, r);
        }
    }
}

} // verus!
