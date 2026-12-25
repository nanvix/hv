// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-spec's steps for an exit that hv serves itself in a stage A VP's run (`super`): the VP's `Run`
//! to the exit, and then `exit::handled`, for an exception that hv reflects and for the exits that
//! `switch::effected` covers, or the exit's own step or, for a flush, two of them.

use vstd::prelude::*;

use hv_spec::exit::flush::{child_call, fast_call, flush_done};
use hv_spec::exit::{Exit, ExitInfo as Report, exit, handled};
use hv_spec::invariant::inv;
use hv_spec::prim::ROOT;
use hv_spec::state::{Backend, State};
use hv_spec::system::proofs::elsewhere::lemma_runs_stay;
use hv_spec::system::proofs::elsewhere::wait::lemma_wait_ends;
use hv_spec::system::proofs::lemma_runs_inv;
use hv_spec::system::{Step as SpecStep, keeps_wait, stays, waits};
use hv_virt::block::ControlBlock;
use hv_virt::exit::Exit as HvExit;

use super::exits::{lemma_at_exit, lemma_exits, lemma_out};
use super::planned::lemma_sound;
use super::spec::{Leg, Way, holds, on_child, runs_child, sided, sound};
use crate::apic::history::LocalView;
use crate::child::steps::Step;
use crate::child::{Exited, Served};
use crate::switch::answered::{lemma_flush_regs, lemma_own_regs, lemma_synthetic_step};
use crate::switch::effected::lemma_effected_regs;
use crate::switch::flushed::{flush_run, lemma_flushed_a};
use crate::switch::own::{
    lemma_answered_a, lemma_flush_done, lemma_own_step, lemma_regs_only_stays, own_step,
};
use crate::switch::reflected::lemma_injected_a;
use crate::switch::served::lemma_served_a;
use crate::switch::serving::{self, answers, flushes, grounds};

verus! {

/// The run's step is an exit that hv served itself, as `x` says.
pub open spec fn is_served<B: ControlBlock>(leg: Leg<B>, x: Served<B>) -> bool {
    leg.step == Step::Served(x) && leg.starts()
}

/// hv-spec allows a flush's `fast_call` where the VP `v` that CPU `cpu` runs in `b` made the call, for whose
/// exit, `x`, `b` has the grounds. It leaves the VP as it is, waiting for its targets.
proof fn lemma_begins<B: ControlBlock>(leg: Leg<B>, x: Served<B>, b: State, m: Report) -> (c: State)
    requires
        runs_child(b, leg.cpu, leg.v, leg.from.rec.apic),
        grounds(b, leg.cpu, x),
        flushes(b, leg.v, x),
    ensures
        leg.exits(b, c, Exit::FastCall { input: x.read.input }, m),
        on_child(c, leg.cpu, leg.v, leg.from.rec.apic),
        waits(c, leg.v),
        c.vp(leg.v) == b.vp(leg.v),
{
    let input = x.read.input;
    let c = fast_call(b, leg.v, child_call(b.vp(leg.v).regs, input), m);
    assert(leg.exits(b, c, Exit::FastCall { input }, m)) by {
        reveal(Leg::exits);
    }
    lemma_own_runs(leg, b, c, Exit::FastCall { input }, m);
    c
}

/// hv-spec has the steps for a call that flushes, in both stages, once the VP ran to it: its `fast_call`,
/// steps from elsewhere after which the flush can complete (`elsewhere::wait::lemma_wait_ends`), and
/// `FlushDone`. That these are the steps that came while hv waited isn't said (#2820).
proof fn lemma_flushes<B: ControlBlock>(leg: Leg<B>, x: Served<B>) -> (r: (Way, State))
    requires
        is_served(leg, x),
        runs_child(leg.ran(x.exited.at()), leg.cpu, leg.v, leg.from.rec.apic),
        grounds(leg.ran(x.exited.at()), leg.cpu, x),
        flushes(leg.ran(x.exited.at()), leg.v, x),
        leg.side is Some == x.exited.ran.apic,
        leg.side matches Some(l) ==> sided(leg.ran(x.exited.at()).vp(leg.v), l, leg.from.left),
    ensures
        leg.serves(x, leg.ran(x.exited.at()), r.1, r.0),
{
    let (b, m, cpu, v) = (leg.ran(x.exited.at()), x.exited.report(), leg.cpu, leg.v);
    let input = x.read.input;
    let c = lemma_begins(leg, x, b, m);
    assert(inv(b) && inv(c)) by {
        reveal(sound);
    }
    let (others, w) = lemma_wait_ends(c, cpu);
    let t = flush_done(w, v, m);
    assert(exit(w, t, cpu, Exit::FlushDone, m));
    assert(flush_run(b, c, others, w, t, cpu, input, m, m)) by {
        reveal(Leg::exits);
    }
    let way = Way::Flush { input, begun: c, others, waited: w, side: leg.side };
    assert(leg.serves(x, b, t, way)) by {
        reveal(Leg::serves);
    }
    (way, t)
}

/// hv-spec has a step for an exit that hv serves itself, in both stages, once the VP ran to it, if its
/// state has the grounds for it (`switch::serving`), or for a call that flushes, the steps of a flush
/// (`lemma_flushes`).
pub(super) proof fn lemma_serves<B: ControlBlock>(leg: Leg<B>, x: Served<B>)
    requires
        is_served(leg, x),
        !(x.exited.info.exit is Exception),
        leg.runs(x.exited.at()),
        runs_child(leg.ran(x.exited.at()), leg.cpu, leg.v, leg.from.rec.apic),
        grounds(leg.ran(x.exited.at()), leg.cpu, x),
        leg.side is Some == x.exited.ran.apic,
        leg.side matches Some(l) ==> sided(leg.ran(x.exited.at()).vp(leg.v), l, leg.from.left),
    ensures
        exists|t: State| #[trigger] leg.takes(t),
{
    let (b, m) = (leg.ran(x.exited.at()), x.exited.report());
    let (way, t) = if flushes(b, leg.v, x) {
        lemma_flushes(leg, x)
    } else if answers(x) {
        let (y, t) = serving::lemma_answered(b, leg.cpu, x, m);
        assert(leg.exits(b, t, y, m)) by {
            reveal(Leg::exits);
        }
        (Way::Own(y), t)
    } else {
        assert(!b.partitions[ROOT].apic) by {
            reveal(sound);
        }
        let y = serving::lemma_handled(b, leg.cpu, x, m);
        let t = handled(b, leg.v, y, m);
        assert(leg.exits(b, t, y, m)) by {
            reveal(Leg::exits);
        }
        (Way::Handled(y), t)
    };
    assert(leg.serves(x, b, t, way)) by {
        reveal(Leg::serves);
    }
    assert(leg.takes(t)) by {
        reveal(Leg::takes);
    }
}

/// An exit that hv served itself leaves the VP out of its entry, as the record has it.
proof fn lemma_done<B: ControlBlock>(leg: Leg<B>, x: Served<B>, t: State)
    requires
        is_served(leg, x),
        runs_child(t, leg.cpu, leg.v, false),
        holds(t, leg.v, x.exited.rec),
        !x.exited.ran.apic,
        leg.side is None,
    ensures
        leg.leads(t),
{
    reveal(Exited::served);
    lemma_out(t, leg.cpu, leg.v, leg.to);
}

/// An exit that hv-spec's `exit::handled` takes leaves the VP running on its CPU.
pub(super) proof fn lemma_handled_runs<B: ControlBlock>(
    leg: Leg<B>,
    b: State,
    t: State,
    x: Exit,
    m: Report,
)
    requires
        runs_child(b, leg.cpu, leg.v, leg.from.rec.apic),
        leg.exits(b, t, x, m),
        t == handled(b, leg.v, x, m),
    ensures
        runs_child(t, leg.cpu, leg.v, leg.from.rec.apic),
{
    reveal(Leg::exits);
    lemma_sound(b, t, SpecStep::Exit { cpu: leg.cpu, exit: x, info: m });
}

/// An exit that hv answers with an hv-spec step of its own leaves the VP running on its CPU, waiting for a
/// flush only if it's a call that flushes.
pub(super) proof fn lemma_own_runs<B: ControlBlock>(
    leg: Leg<B>,
    b: State,
    t: State,
    x: Exit,
    m: Report,
)
    requires
        runs_child(b, leg.cpu, leg.v, leg.from.rec.apic),
        leg.exits(b, t, x, m),
        own_step(b, leg.cpu, x),
    ensures
        on_child(t, leg.cpu, leg.v, leg.from.rec.apic),
        stays(b, t, leg.cpu),
        waits(t, leg.v) == (x matches Exit::FastCall { input } && child_call(
            b.vp(leg.v).regs,
            input,
        ) is Flush),
{
    reveal(Leg::exits);
    lemma_sound(b, t, SpecStep::Exit { cpu: leg.cpu, exit: x, info: m });
    lemma_own_step(b, t, leg.cpu, x, m);
    lemma_regs_only_stays(b, t, leg.cpu);
}

/// A child's flush leaves the VP running on its CPU.
pub(super) proof fn lemma_flush_runs<B: ControlBlock>(
    leg: Leg<B>,
    b: State,
    c: State,
    others: Seq<SpecStep>,
    w: State,
    t: State,
    input: Option<Seq<u8>>,
    m: Report,
)
    requires
        runs_child(b, leg.cpu, leg.v, leg.from.rec.apic),
        flush_run(b, c, others, w, t, leg.cpu, input, m, m),
    ensures
        runs_child(t, leg.cpu, leg.v, leg.from.rec.apic),
{
    reveal(Leg::exits);
    let cpu = leg.cpu;
    let call = Exit::FastCall { input };
    assert(leg.exits(b, c, call, m));
    lemma_own_runs(leg, b, c, call, m);
    assert(sound(w)) by {
        reveal(sound);
        lemma_runs_inv(c, others, w);
    }
    assert(stays(c, w, cpu) && keeps_wait(c, w, cpu)) by {
        reveal(sound);
        lemma_runs_stay(c, others, w, cpu);
    }
    assert(on_child(w, cpu, leg.v, leg.from.rec.apic));
    assert(leg.exits(w, t, Exit::FlushDone, m));
    lemma_sound(w, t, SpecStep::Exit { cpu, exit: Exit::FlushDone, info: m });
    lemma_flush_done(w, t, cpu, m);
    lemma_regs_only_stays(w, t, cpu);
}

/// An exception that hv reflects (`reflected::lemma_injected_a`, `served::lemma_served_a`).
proof fn lemma_injected<B: ControlBlock>(leg: Leg<B>, x: Served<B>)
    requires
        is_served(leg, x),
        leg.given(),
        !leg.from.rec.apic,
        x.exited.info.exit is Exception,
    ensures
        leg.goes(),
{
    let (e, m) = (x.exited, x.exited.report());
    let b = leg.ran(e.ran);
    let end = handled(b, leg.v, Exit::Local, m);
    lemma_at_exit(leg, e, e.ran);
    assert forall|t: State| #[trigger] leg.takes(t) == (t == end) by {
        reveal(Leg::takes);
        lemma_exits(leg, b, t, Exit::Local, m);
    }
    assert(leg.takes(end));
    lemma_exits(leg, b, end, Exit::Local, m);
    lemma_injected_a(b, leg.cpu, e, m);
    lemma_served_a(b, leg.cpu, e, Exit::Local, m);
    lemma_handled_runs(leg, b, end, Exit::Local, m);
    lemma_done(leg, x, end);
}

/// An exit that hv answers with an hv-spec step of its own, `y` (`answered::lemma_own_regs`,
/// `own::lemma_answered_a`).
proof fn lemma_answered<B: ControlBlock>(leg: Leg<B>, x: Served<B>, y: Exit, t: State)
    requires
        is_served(leg, x),
        leg.given(),
        !leg.from.rec.apic,
        leg.serves(x, leg.ran(x.exited.at()), t, Way::Own(y)),
    ensures
        leg.leads(t),
{
    let (e, m, cpu) = (x.exited, x.exited.report(), leg.cpu);
    let b = leg.ran(e.at());
    reveal(Leg::serves);
    lemma_at_exit(leg, e, e.at());
    assert(exit(b, t, cpu, y, m)) by {
        reveal(Leg::exits);
    }
    lemma_own_regs(b, t, cpu, y, m, e, x.calls, x.read, arbitrary(), None);
    match (e.info.exit, y) {
        (HvExit::Msr { msr, write }, Exit::Msr { tsc, .. }) => {
            lemma_synthetic_step(leg.v, msr, write, tsc);
        },
        _ => {},
    }
    lemma_own_runs(leg, b, t, y, m);
    lemma_answered_a(b, t, cpu, e, m);
    lemma_done(leg, x, t);
}

/// A child's flush that hv serves, with the steps from elsewhere while hv waits for its targets
/// (`answered::lemma_flush_regs`, `flushed::lemma_flushed_a`).
proof fn lemma_flushed<B: ControlBlock>(
    leg: Leg<B>,
    x: Served<B>,
    input: Option<Seq<u8>>,
    begun: State,
    others: Seq<SpecStep>,
    waited: State,
    side: Option<LocalView>,
    t: State,
)
    requires
        is_served(leg, x),
        leg.given(),
        !leg.from.rec.apic,
        leg.serves(x, leg.ran(x.exited.at()), t, Way::Flush { input, begun, others, waited, side }),
    ensures
        leg.leads(t),
{
    let (e, m, cpu) = (x.exited, x.exited.report(), leg.cpu);
    let b = leg.ran(e.at());
    let (c, w, l) = (begun, waited, arbitrary());
    reveal(Leg::serves);
    lemma_at_exit(leg, e, e.at());
    lemma_flush_regs(b, c, others, w, t, cpu, input, m, m, e, x.calls, x.read, l, None, l, None);
    lemma_flushed_a(b, c, others, w, t, cpu, input, m, m, e, m);
    lemma_flush_runs(leg, b, c, others, w, t, input, m);
    lemma_done(leg, x, t);
}

/// Any other exit that hv handles itself, as hv-spec's exit `y` (`effected::lemma_effected_regs`,
/// `served::lemma_served_a`).
proof fn lemma_effected<B: ControlBlock>(leg: Leg<B>, x: Served<B>, y: Exit, t: State)
    requires
        is_served(leg, x),
        leg.given(),
        !leg.from.rec.apic,
        x.syscfg == (leg.s.platform.backend == Backend::Svm),
        leg.serves(x, leg.ran(x.exited.at()), t, Way::Handled(y)),
    ensures
        leg.leads(t),
{
    let (e, m) = (x.exited, x.exited.report());
    let b = leg.ran(e.at());
    reveal(Leg::serves);
    lemma_at_exit(leg, e, e.at());
    lemma_effected_regs(b, leg.v, y, m, e, x.calls, x.read, x.syscfg, arbitrary(), None);
    lemma_served_a(b, leg.cpu, e, y, m);
    lemma_handled_runs(leg, b, t, y, m);
    lemma_done(leg, x, t);
}

/// An exit that hv serves itself: the VP's `Run`, and hv-spec's steps for the exit (`Leg::serves`).
pub(super) proof fn lemma_served<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
        !leg.from.rec.apic,
        leg.step is Served,
    ensures
        leg.goes(),
{
    let x = leg.step->Served_0;
    if x.exited.info.exit is Exception {
        lemma_injected(leg, x);
    } else {
        let b = leg.ran(x.exited.at());
        lemma_at_exit(leg, x.exited, x.exited.at());
        assert({
            &&& x.syscfg == (leg.s.platform.backend == Backend::Svm)
            &&& grounds(b, leg.cpu, x)
        }) by {
            reveal(Leg::given);
        }
        lemma_serves(leg, x);
        assert forall|t: State| #[trigger] leg.takes(t) implies leg.leads(t) by {
            assert(exists|way: Way| #[trigger] leg.serves(x, b, t, way)) by {
                reveal(Leg::takes);
            }
            match choose|way: Way| #[trigger] leg.serves(x, b, t, way) {
                Way::Own(y) => lemma_answered(leg, x, y, t),
                Way::Flush { input, begun, others, waited, side } => {
                    lemma_flushed(leg, x, input, begun, others, waited, side, t);
                },
                Way::Handled(y) => lemma_effected(leg, x, y, t),
            }
        }
    }
}

} // verus!
