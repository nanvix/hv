// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-spec follows a stage A VP's run (T7, #3034).
//!
//! A run returns the list of its steps (`child::steps::Steps`), each with the fact that a lemma of
//! `switch` shows to be a step of hv-spec's. This module takes hv-spec along the whole list. From a
//! state that holds the VP as the run's start does (`spec::at`), hv-spec has steps of its own for
//! each of the run's (`spec::Leg::takes`), one after the other, whatever the other CPUs, the root,
//! and the devices do in between (`spec::between`). Each leads to a state that holds the VP as the
//! list's next point does, and after the run's last step, the VP is idle, as the record that the run
//! returns holds it (`spec::follows`, `lemma_run`).
//!
//! hv-spec's `Run` lets a running VP's registers be any. So between an entry and its exit, the
//! model's registers are open, and the exit's step starts with the VP's `Run` to the ones that the
//! record holds there (`spec::Leg::ran`). That the processor leaves those is #3026's.
//!
//! What hv-spec's steps need and the list doesn't say is a premise by name (`spec::Leg::given`).

use vstd::prelude::*;

use hv_spec::prim::{CpuId, VpRef};
use hv_spec::state::State;
use hv_spec::system::Step as SpecStep;
use hv_spec::system::proofs::elsewhere::lemma_runs_stay;
use hv_spec::system::proofs::lemma_runs_inv;
use hv_virt::block::ControlBlock;

use crate::child::Stop;
use crate::child::steps::{Phase, Point, Step, Steps};
use crate::record::Record;

pub mod exits;
pub mod planned;
pub mod served;
pub mod spec;

use exits::{lemma_forwarded, lemma_passed, lemma_reflected, lemma_shut};
use planned::{lemma_no_step, lemma_planned, lemma_yielded};
use served::lemma_served;
use spec::{Leg, at, between, follows, leg, sound};

verus! {

/// Steps from elsewhere keep the VP as the run's point holds it: they change only its pending
/// events, which a stage A VP's slot keeps.
proof fn lemma_between<B: ControlBlock>(
    s: State,
    others: Seq<SpecStep>,
    b: State,
    cpu: CpuId,
    v: VpRef,
    p: Point<B>,
)
    requires
        at(s, cpu, v, p),
        between(s, others, b, cpu),
    ensures
        at(b, cpu, v, p),
{
    reveal(at);
    reveal(sound);
    lemma_runs_stay(s, others, b, cpu);
    lemma_runs_inv(s, others, b);
}

/// hv-spec has steps for a step of the run whose needs are given, and they lead to where it does.
/// It only routes: each kind of step has a lemma of its own.
proof fn lemma_goes<B: ControlBlock>(leg: Leg<B>)
    requires
        leg.starts(),
        leg.given(),
    ensures
        leg.goes(),
{
    hide(Leg::starts);
    hide(Leg::goes);
    match leg.step {
        Step::Planned(_) => lemma_planned(leg),
        Step::Ran | Step::PicBack(_) => lemma_no_step(leg),
        Step::Passed(_) => lemma_passed(leg),
        Step::Forwarded(..) => lemma_forwarded(leg),
        Step::Shut(_) => lemma_shut(leg),
        Step::Reflected(_) => lemma_reflected(leg),
        Step::Served(_) => lemma_served(leg),
        Step::Yield(_) => lemma_yielded(leg),
        Step::Untaken(_)
        | Step::Probed(_)
        | Step::Accessed(_)
        | Step::Halted(..)
        | Step::Unstated(..)
        | Step::Halt(_) => {
            reveal(Leg::given);
        },
    }
}

/// `lemma_run`, from the run's step `i` on.
proof fn lemma_follows<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    v: VpRef,
    run: Steps<B>,
    rec: Record<B>,
    left: Option<u8>,
    phase: Phase,
    stop: Option<Stop>,
    i: nat,
)
    requires
        run.ends(rec, left, phase, stop),
        i <= run.steps.len(),
        at(s, cpu, v, run.at(i as int)),
    ensures
        follows(s, cpu, v, run, i),
    decreases run.steps.len() - i,
{
    hide(Step::ok);
    if i < run.steps.len() {
        run.lemma_steps(rec, left, phase, stop);
        assert forall|others: Seq<SpecStep>, b: State| #[trigger]
            between(s, others, b, cpu) && leg(run, i, b, cpu, v).given() implies {
            let leg = leg(run, i, b, cpu, v);
            &&& exists|t: State| #[trigger] leg.takes(t)
            &&& forall|t: State| #[trigger]
                leg.takes(t) ==> if leg.step.stop() is Some {
                    leg.leads(t)
                } else {
                    follows(t, cpu, v, run, i + 1)
                }
        } by {
            let leg = leg(run, i, b, cpu, v);
            lemma_between(s, others, b, cpu, v, leg.from);
            lemma_goes(leg);
            if leg.step.stop() is None {
                assert forall|t: State| #[trigger] leg.takes(t) implies follows(
                    t,
                    cpu,
                    v,
                    run,
                    i + 1,
                ) by {
                    lemma_follows(t, cpu, v, run, rec, left, phase, stop, i + 1);
                }
            }
        }
    }
}

/// hv-spec follows a stage A VP's run (`follows`): from any state `s` that holds the VP `v`, which CPU
/// `cpu` runs, as the run's start does, given what each step needs where hv-spec's steps for it start
/// (`Leg::given`). `child::run` returns such a list (`child::steps::Steps::ends`), and a dispatch hands
/// it on (`dispatch::ran::Ran`).
pub proof fn lemma_run<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    v: VpRef,
    run: Steps<B>,
    rec: Record<B>,
    left: Option<u8>,
    stop: Stop,
)
    requires
        run.ends(rec, left, Phase::Out, Some(stop)),
        at(s, cpu, v, run.first()),
    ensures
        follows(s, cpu, v, run, 0),
{
    run.lemma_steps(rec, left, Phase::Out, Some(stop));
    lemma_follows(s, cpu, v, run, rec, left, Phase::Out, Some(stop), 0);
}

} // verus!
