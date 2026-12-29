// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-spec's steps for a stage B VP's exits but those that hold the VP's lock (`super`): the ones of a
//! stage A VP (`super::super::exits`, `super::super::served`), with the APIC side that the VP has.

use vstd::prelude::*;

use hv_spec::abi::apic::vlapic_names;
use hv_spec::exit::{Exit, ExitInfo as Report, exit, handled, to_root};
use hv_spec::state::{Backend, State};
use hv_spec::system::proofs::elsewhere::{lemma_runs_stay, lemma_stays_trans};
use hv_spec::system::stays;
use hv_virt::block::ControlBlock;
use hv_virt::exit::Exit as HvExit;

use super::super::exits::{lemma_exits, lemma_forwards, lemma_out, lemma_sends};
use super::super::planned::lemma_yield;
use super::super::served::{
    is_served, lemma_flush_runs, lemma_handled_runs, lemma_own_runs, lemma_serves,
};
use super::super::side::{lemma_modeled, lemma_models};
use super::super::spec::{Leg, Way, at, ended, holds, runs_child, sided, sound, worked};
use super::super::told::{lemma_forwarded_grounds, lemma_serving_grounds};
use super::work::lemma_runs;
use crate::apic::history::LocalView;
use crate::apic::plan::spec::tied_view;
use crate::child::{Exited, Served, concluded};
use crate::switch::answered::{lemma_flush_regs, lemma_own_regs, lemma_synthetic_step};
use crate::switch::effected::lemma_effected_regs;
use crate::switch::exited::lemma_exited_b;
use crate::switch::flushed::{lemma_flush_events, lemma_flushed_b};
use crate::switch::forwarded::is_exit;
use crate::switch::own::{lemma_answered_b, lemma_own_step, lemma_regs_only_stays};
use crate::switch::reflected::{lemma_injected_b, lemma_reflected_b, uncut};
use crate::switch::served::lemma_served_b;
use crate::switch::serving;
use crate::switch::shut::lemma_shut_b;
use crate::switch::stage_b::side::models;
use crate::switch::unplanned::lemma_unplanned_b;
use crate::vps::regs::spec::held;

verus! {

/// An exit after which the VP just runs on.
pub(in crate::switch::follows) proof fn lemma_passed<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        leg.step is Passed,
    ensures
        leg.goes(),
{
    reveal(Leg::takes);
    reveal(Exited::ok);
    let e = leg.step->Passed_0;
    let t = leg.ran(e.rec);
    lemma_runs(leg, e.rec);
    lemma_modeled(t, leg.v, e.rec, leg.side->Some_0, leg.from.left);
    lemma_out(t, leg.cpu, leg.v, leg.to);
    assert(leg.takes(t));
}

/// An exit that hv forwards (`exited::lemma_exited_b`), or hv's own return for an entry that the
/// backend held back.
pub(in crate::switch::follows) proof fn lemma_forwarded<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        leg.step is Forwarded,
    ensures
        leg.goes(),
{
    let (e, stop) = (leg.step->Forwarded_0, leg.step->Forwarded_1);
    let (b, m, cpu, l) = (leg.ran(e.rec), e.report(), leg.cpu, leg.side->Some_0);
    assert(e.at() == e.rec && e.rec.apic && e.rec.table() == e.ran.table() && e.rec.run_page
        == e.ran.run_page) by {
        reveal(Exited::ok);
    }
    lemma_runs(leg, e.rec);
    lemma_forwarded_grounds(leg, e, stop);
    lemma_sends(leg, e, stop);
    assert forall|t: State| #[trigger] leg.takes(t) implies leg.leads(t) by {
        reveal(Leg::takes);
        let x = choose|x: Exit| #[trigger]
            leg.exits(b, t, x, m) && is_exit(true, e.info.exit, x) && t == to_root(b, cpu, x, m);
        lemma_forwards(e.info.exit, true, x);
        if x is Yield {
            lemma_unplanned_b(b, cpu, e.rec, l, leg.from.left, m);
        } else {
            lemma_exited_b(b, cpu, e, l, leg.from.left, x);
        }
    }
}

/// An exit that shuts the VP down (`shut::lemma_shut_b`).
pub(in crate::switch::follows) proof fn lemma_shut<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        leg.step is Shut,
    ensures
        leg.goes(),
{
    let e = leg.step->Shut_0;
    let (b, x, m) = (leg.ran(e.rec), Exit::TripleFault, e.report());
    assert(e.rec.apic && e.rec.table() == e.ran.table() && e.rec.run_page == e.ran.run_page) by {
        reveal(Exited::shut);
    }
    lemma_runs(leg, e.rec);
    lemma_shut_b(b, leg.cpu, e, leg.side->Some_0, leg.from.left);
    assert forall|t: State| #[trigger] leg.takes(t) == (t == to_root(b, leg.cpu, x, m)) by {
        reveal(Leg::takes);
        lemma_exits(leg, b, t, x, m);
    }
    assert(leg.takes(to_root(b, leg.cpu, x, m)));
}

/// An exception that hv reflects and that shuts the VP down (`reflected::lemma_reflected_b`).
pub(in crate::switch::follows) proof fn lemma_reflected<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        leg.step is Reflected,
    ensures
        leg.goes(),
{
    let e = leg.step->Reflected_0;
    let (b, m) = (leg.ran(e.ran), e.report());
    let u = handled(b, leg.v, Exit::Local, m);
    let end = to_root(u, leg.cpu, Exit::TripleFault, uncut(m));
    lemma_runs(leg, e.ran);
    lemma_reflected_b(b, leg.cpu, e, leg.side->Some_0, leg.from.left, m);
    assert forall|t: State| #[trigger] leg.takes(t) == (t == end) by {
        reveal(Leg::takes);
        lemma_exits(leg, b, u, Exit::Local, m);
        lemma_exits(leg, u, t, Exit::TripleFault, uncut(m));
    }
    assert(leg.takes(end));
}

/// Where hv only read that the vLAPIC claims the page at which the VP faulted, or found that it no longer
/// does, the VP makes its access again, from the record that the exit left but for the delivery to redo:
/// it just runs on.
proof fn lemma_again<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        leg.step is Finished,
        leg.claimed(),
    ensures
        leg.goes(),
{
    reveal(Leg::takes);
    reveal(concluded);
    let rec = leg.to.rec;
    let t = leg.ran(rec);
    lemma_runs(leg, rec);
    lemma_modeled(t, leg.v, rec, leg.side->Some_0, leg.from.left);
    lemma_out(t, leg.cpu, leg.v, leg.to);
    assert(leg.takes(t));
}

/// Once hv did its work for an exit, the run goes on with no step, since the record that hv leaves holds
/// the VP already, as `at` has it at the exit (`worked`), or ends as hv's own return
/// (`unplanned::lemma_unplanned_b`).
proof fn lemma_worked<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        leg.step is Finished,
        !leg.claimed(),
    ensures
        leg.goes(),
{
    reveal(at);
    reveal(concluded);
    let (s, cpu, rec) = (leg.s, leg.cpu, leg.to.rec);
    let (l, pic, first) = (leg.side->Some_0, leg.from.left, arbitrary());
    assert(worked(leg.from) && ended(leg.from, rec));
    assert(rec.apic && leg.side is Some && sided(s.vp(leg.v), l, pic) && holds(s, leg.v, rec)) by {
        reveal(Leg::given);
    }
    if leg.step->Finished_0 is None {
        assert forall|t: State| #[trigger] leg.takes(t) == (t == s) by {
            reveal(Leg::takes);
        }
        assert(leg.takes(s));
    } else {
        lemma_models(s, leg.v, rec, l, pic);
        assert forall|t: State| #[trigger] leg.takes(t) implies leg.leads(t) by {
            let m = choose|m: Report| #[trigger] leg.exits(s, t, Exit::Yield, m);
            assert(leg.exits(s, t, Exit::Yield, m)) by {
                reveal(Leg::takes);
            }
            lemma_yield(leg, t, m);
            lemma_unplanned_b(s, cpu, rec, l, pic, m);
        }
        let t = to_root(s, cpu, Exit::Yield, first);
        lemma_yield(leg, t, first);
        assert(leg.takes(t)) by {
            reveal(Leg::takes);
        }
    }
}

/// The end of an exit for which hv did its work under the VP's lock (`steps::finished`).
pub(in crate::switch::follows) proof fn lemma_finished<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        leg.step is Finished,
    ensures
        leg.goes(),
{
    if leg.claimed() {
        lemma_again(leg);
    } else {
        lemma_worked(leg);
    }
}

/// An exit that hv served itself leaves the VP out of its entry, as the record's model has it, with some
/// APIC side.
proof fn lemma_done<B: ControlBlock>(leg: Leg<B>, x: Served<B>, t: State, l: LocalView)
    requires
        is_served(leg, x),
        x.exited.ran.apic,
        runs_child(t, leg.cpu, leg.v, true),
        models(t.vp(leg.v), x.exited.rec, l, leg.from.left),
        tied_view(l),
        leg.from.left matches Some(v) ==> 16 <= v,
    ensures
        leg.leads(t),
{
    reveal(Exited::served);
    lemma_modeled(t, leg.v, x.exited.rec, l, leg.from.left);
    lemma_out(t, leg.cpu, leg.v, leg.to);
}

/// An exception that hv reflects (`reflected::lemma_injected_b`, `served::lemma_served_b`).
proof fn lemma_injected<B: ControlBlock>(leg: Leg<B>, x: Served<B>)
    requires
        is_served(leg, x),
        leg.given(),
        x.exited.ran.apic,
        x.exited.info.exit is Exception,
    ensures
        leg.goes(),
{
    let (e, m, l) = (x.exited, x.exited.report(), leg.side->Some_0);
    let b = leg.ran(e.ran);
    let end = handled(b, leg.v, Exit::Local, m);
    lemma_runs(leg, e.ran);
    assert forall|t: State| #[trigger] leg.takes(t) == (t == end) by {
        reveal(Leg::takes);
        lemma_exits(leg, b, t, Exit::Local, m);
    }
    assert(leg.takes(end));
    lemma_exits(leg, b, end, Exit::Local, m);
    lemma_injected_b(b, leg.cpu, e, l, leg.from.left, m);
    lemma_served_b(b, leg.cpu, e, l, leg.from.left, Exit::Local, m);
    lemma_handled_runs(leg, b, end, Exit::Local, m);
    lemma_done(leg, x, end, l);
}

/// An exit that hv answers with an hv-spec step of its own, `y` (`answered::lemma_own_regs`,
/// `own::lemma_answered_b`).
proof fn lemma_answered<B: ControlBlock>(leg: Leg<B>, x: Served<B>, y: Exit, t: State)
    requires
        is_served(leg, x),
        leg.given(),
        x.exited.ran.apic,
        leg.serves(x, leg.ran(x.exited.at()), t, Way::Own(y)),
    ensures
        leg.leads(t),
{
    let (e, m, cpu, l) = (x.exited, x.exited.report(), leg.cpu, leg.side->Some_0);
    let (b, pic) = (leg.ran(e.at()), leg.from.left);
    reveal(Leg::serves);
    lemma_runs(leg, e.at());
    assert(exit(b, t, cpu, y, m)) by {
        reveal(Leg::exits);
    }
    lemma_own_regs(b, t, cpu, y, m, e, x.calls, x.read, l, pic);
    match (e.info.exit, y) {
        (HvExit::Msr { msr, write }, Exit::Msr { tsc, .. }) => {
            lemma_synthetic_step(leg.v, msr, write, tsc);
        },
        _ => {},
    }
    lemma_own_runs(leg, b, t, y, m);
    lemma_own_step(b, t, cpu, y, m);
    lemma_answered_b(b, t, cpu, e, l, pic, m);
    lemma_done(leg, x, t, l);
}

/// A child's flush that hv serves: the VP has another APIC side where the wait ends, with what reached
/// it meanwhile (`answered::lemma_flush_regs`, `flushed::lemma_flushed_b`).
proof fn lemma_flushed<B: ControlBlock>(leg: Leg<B>, x: Served<B>, way: Way, t: State)
    requires
        is_served(leg, x),
        leg.given(),
        x.exited.ran.apic,
        way is Flush,
        leg.serves(x, leg.ran(x.exited.at()), t, way),
    ensures
        leg.leads(t),
{
    let (e, m, cpu, v) = (x.exited, x.exited.report(), leg.cpu, leg.v);
    let (b, first, pic) = (leg.ran(e.at()), leg.side->Some_0, leg.from.left);
    reveal(Leg::serves);
    if let Way::Flush { input, begun: c, others, waited: w, side: Some(l) } = way {
        lemma_runs(leg, e.at());
        lemma_flush_events(b, c, others, w, t, cpu, input, m, m);
        assert(stays(b, w, cpu)) by {
            let call = Exit::FastCall { input };
            lemma_own_step(b, c, cpu, call, m);
            lemma_regs_only_stays(b, c, cpu);
            assert(leg.exits(b, c, call, m)) by {
                reveal(Leg::exits);
            }
            lemma_own_runs(leg, b, c, call, m);
            reveal(sound);
            lemma_runs_stay(c, others, w, cpu);
            lemma_stays_trans(b, c, w, cpu);
        }
        assert(w.vp(v).regs.remove_keys(vlapic_names()) == b.vp(v).regs.remove_keys(
            vlapic_names(),
        ));
        assert(holds(w, v, e.at())) by {
            lemma_modeled(b, v, e.at(), first, pic);
        }
        lemma_models(w, v, e.at(), l, pic);
        lemma_flush_regs(
            b,
            c,
            others,
            w,
            t,
            cpu,
            input,
            m,
            m,
            e,
            x.calls,
            x.read,
            first,
            pic,
            l,
            pic,
        );
        lemma_flushed_b(b, c, others, w, t, cpu, input, m, m, e, l, pic, m);
        lemma_flush_runs(leg, b, c, others, w, t, input, m);
        lemma_done(leg, x, t, l);
    }
}

/// Any other exit that hv handles itself, as hv-spec's exit `y` (`effected::lemma_effected_regs`,
/// `served::lemma_served_b`).
proof fn lemma_effected<B: ControlBlock>(leg: Leg<B>, x: Served<B>, y: Exit, t: State)
    requires
        is_served(leg, x),
        leg.given(),
        x.exited.ran.apic,
        x.syscfg == (leg.s.platform.backend == Backend::Svm),
        leg.serves(x, leg.ran(x.exited.at()), t, Way::Handled(y)),
    ensures
        leg.leads(t),
{
    let (e, m, l) = (x.exited, x.exited.report(), leg.side->Some_0);
    let (b, pic) = (leg.ran(e.at()), leg.from.left);
    reveal(Leg::serves);
    lemma_runs(leg, e.at());
    lemma_effected_regs(b, leg.v, y, m, e, x.calls, x.read, x.syscfg, l, pic);
    lemma_served_b(b, leg.cpu, e, l, pic, y, m);
    lemma_handled_runs(leg, b, t, y, m);
    lemma_done(leg, x, t, l);
}

/// An exit that hv serves itself.
pub(in crate::switch::follows) proof fn lemma_served<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        leg.step is Served,
    ensures
        leg.goes(),
{
    let x = leg.step->Served_0;
    if x.exited.info.exit is Exception {
        lemma_injected(leg, x);
    } else {
        let b = leg.ran(x.exited.at());
        lemma_runs(leg, x.exited.at());
        assert({
            &&& x.syscfg == (leg.s.platform.backend == Backend::Svm)
            &&& serving::values(b, leg.cpu, x)
            &&& serving::unwaiting(b, leg.v, x)
            &&& serving::flushes(b, leg.v, x) ==> exists|t: State| #[trigger] leg.takes(t)
        }) by {
            reveal(Leg::given);
        }
        lemma_serving_grounds(leg, x);
        if !serving::flushes(b, leg.v, x) {
            lemma_serves(leg, x);
        }
        assert forall|t: State| #[trigger] leg.takes(t) implies leg.leads(t) by {
            assert(exists|way: Way| #[trigger] leg.serves(x, b, t, way)) by {
                reveal(Leg::takes);
            }
            let way = choose|way: Way| #[trigger] leg.serves(x, b, t, way);
            match way {
                Way::Own(y) => lemma_answered(leg, x, y, t),
                Way::Flush { .. } => lemma_flushed(leg, x, way, t),
                Way::Handled(y) => lemma_effected(leg, x, y, t),
            }
        }
    }
}

} // verus!
