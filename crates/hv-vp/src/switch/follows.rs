// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-spec follows a VP's run (T7, #3034).
//!
//! A run returns the list of its steps (`child::steps::Steps`), each with the fact that a lemma of
//! `switch` shows to be a step of hv-spec's. This module takes hv-spec along the whole list. From a
//! state that holds the VP as the run's start does (`spec::at`), hv-spec has steps of its own for
//! each of the run's (`spec::Leg::takes`), one after the other, whatever the other CPUs, the root,
//! and the devices do in between, and whatever IPIs the VP itself sent (`spec::between`). Each leads
//! to a state that holds the VP as the list's next point does, and after the run's last step, the VP
//! is idle, as the record that the run returns holds it (`spec::follows`, `lemma_run`). Where hv's work
//! for an exit ends the run before that, the rest of the list keeps that record (`tail::lemma_tail`).
//!
//! hv-spec's `Run` lets a running VP's registers be any. So between an entry and its exit, the
//! model's registers are open, and the exit's step starts with the VP's `Run` to the ones that the
//! record holds there (`spec::Leg::ran`), but for the XSAVE area and the MSRs that hv switches in
//! software, which the CPU holds during the run (`live`). The registers that this VP has are the
//! ones on which the CPU runs the child (T6, `finds::run`).
//!
//! A stage B VP's APIC side isn't in its record, and the other CPUs write it, too. Each step of the run
//! that holds the VP's lock finds a side and leaves one, and hv-spec's steps for it lead from the one to
//! the other.
//!
//! What hv-spec's steps need and the list doesn't say is a premise by name (`spec::Leg::given`). The
//! one that every step of a stage B VP's run has is that the side in hv-spec's state is the one that
//! the hold found: the deliveries of the other CPUs, in the order in which they took the VP's lock,
//! are hv-spec's steps from elsewhere, which docs/composition.md argues. In stage A, each plan has one: the
//! events that hv's take found in the VP's slot are pending, or, where the plan took none, those that hv
//! read there (`spec::Leg::at_take`), and none that came in since goes first (`spec::Leg::since`, which
//! `planned::lemma_since` proves of the take, as hv looked again after it).

use vstd::prelude::*;

use hv_spec::prim::{CpuId, VpRef};
use hv_spec::state::State;
use hv_spec::system::Step as SpecStep;
use hv_spec::system::proofs::elsewhere::lemma_runs_stay;
use hv_spec::system::proofs::lemma_runs_inv;
use hv_virt::block::ControlBlock;

use crate::apic::history::LocalView;
use crate::child::steps::{Phase, Point, Step, Steps};
use crate::child::{Stop, concluded};
use crate::record::Record;

pub mod exits;
pub mod live;
pub mod planned;
pub mod served;
pub mod side;
pub mod spec;
pub mod stage_b;
pub mod tail;
pub mod told;

use exits::{lemma_forwarded, lemma_passed, lemma_reflected, lemma_shut};
use live::{lemma_live, lemma_live_over, lemma_live_own, live, live_point, on_cpu};
use planned::{lemma_given, lemma_no_step, lemma_planned, lemma_refused, lemma_yielded};
use served::lemma_served;
use spec::{Leg, at, between, ended, follows, holds, leg, point, sided, sound, worked};

verus! {

/// Steps from elsewhere keep the VP as the run's point holds it: they change only what the record
/// leaves to others, a stage A VP's pending events, and a stage B VP's APIC side.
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
    assert forall|rec: Record<B>| worked(p) && #[trigger] ended(p, rec) implies holds(
        b,
        v,
        rec,
    ) by {
        assert(rec.apic == p.rec.apic) by {
            reveal(concluded);
        }
    }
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
    match leg.step {
        Step::Ran(_) | Step::Asked(_) => lemma_no_step(leg),
        _ if leg.from.rec.apic => stage_b::lemma_goes(leg),
        Step::Planned(..) => lemma_planned(leg),
        Step::Given(_) => lemma_given(leg),
        Step::PicBack(_) => lemma_no_step(leg),
        Step::Passed(_) => lemma_passed(leg),
        Step::Forwarded(..) => lemma_forwarded(leg),
        Step::Shut(_) => lemma_shut(leg),
        Step::Reflected(_) => lemma_reflected(leg),
        Step::Served(_) => lemma_served(leg),
        Step::Yield(..) => lemma_yielded(leg),
        Step::Refused => lemma_refused(leg),
        Step::Untaken(_)
        | Step::Probed(_)
        | Step::Accessed(_)
        | Step::Halted(..)
        | Step::Finished(_)
        | Step::Halt(..) => {
            reveal(Leg::given);
        },
    }
}

/// A run's step has its fact with what the CPU holds of the VP, too (`Leg::starts`).
proof fn lemma_starts<B: ControlBlock>(
    leg: Leg<B>,
    run: Steps<B>,
    after: spec_fn(nat) -> Record<B>,
    i: nat,
)
    requires
        i < run.steps.len(),
        run.steps[i as int].0.ok(run.at(i as int), run.steps[i as int].1),
        leg == spec::leg(run, after, i, leg.s, leg.cpu, leg.v, leg.side),
        at(leg.s, leg.cpu, leg.v, leg.from),
    ensures
        leg.starts(),
{
    let (step, to) = run.steps[i as int];
    let (from, c) = (run.at(i as int), on_cpu(run, after, i + 1));
    lemma_live(step, from, to, c);
    if step is Ran {
        lemma_live_over(from.rec, on_cpu(run, after, i), to.rec, c);
        assert(Point { rec: live(leg.from.rec, leg.to.rec), ..leg.from } == live_point(from, c));
    }
}

/// `lemma_run`, from the run's step `i` on.
proof fn lemma_follows<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    v: VpRef,
    run: Steps<B>,
    after: spec_fn(nat) -> Record<B>,
    rec: Record<B>,
    left: Option<u8>,
    phase: Phase,
    stop: Option<Stop>,
    i: nat,
)
    requires
        run.ends(rec, left, phase, stop),
        i <= run.steps.len(),
        at(s, cpu, v, point(run, after, i)),
    ensures
        follows(s, cpu, v, run, after, i),
    decreases run.steps.len() - i,
{
    if i < run.steps.len() {
        run.lemma_steps(rec, left, phase, stop);
        assert forall|others: Seq<SpecStep>, b: State, side: Option<LocalView>|
            #![trigger between(s, others, b, cpu), leg(run, after, i, b, cpu, v, side)]
            between(s, others, b, cpu) && leg(run, after, i, b, cpu, v, side).given() implies {
            let leg = leg(run, after, i, b, cpu, v, side);
            &&& exists|t: State| #[trigger] leg.takes(t)
            &&& forall|t: State| #[trigger]
                leg.takes(t) ==> leg.leads(t) && (!leg.ends() ==> follows(
                    t,
                    cpu,
                    v,
                    run,
                    after,
                    i + 1,
                ))
        } by {
            let leg = leg(run, after, i, b, cpu, v, side);
            lemma_between(s, others, b, cpu, v, leg.from);
            lemma_starts(leg, run, after, i);
            lemma_goes(leg);
            if !leg.ends() {
                assert forall|t: State| #[trigger] leg.takes(t) implies follows(
                    t,
                    cpu,
                    v,
                    run,
                    after,
                    i + 1,
                ) by {
                    lemma_follows(t, cpu, v, run, after, rec, left, phase, stop, i + 1);
                }
            }
        }
    }
}

/// hv-spec follows a VP's run (`follows`): from any state `s` that holds the VP `v`, which CPU
/// `cpu` runs, as the run's start does, given what each step needs where hv-spec's steps for it start
/// (`Leg::given`). `child::run` returns such a list (`child::steps::Steps::ends`), and a dispatch hands
/// it on (`dispatch::ran::Ran`). It holds whatever the CPU holds of the VP after each of the VP's runs to
/// an exit, `after` (`live::on_cpu`). At the start, that's what the run's first record has.
pub proof fn lemma_run<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    v: VpRef,
    run: Steps<B>,
    after: spec_fn(nat) -> Record<B>,
    rec: Record<B>,
    left: Option<u8>,
    stop: Stop,
)
    requires
        run.ends(rec, left, Phase::Out, Some(stop)),
        at(s, cpu, v, run.first()),
    ensures
        follows(s, cpu, v, run, after, 0),
{
    run.lemma_steps(rec, left, Phase::Out, Some(stop));
    lemma_live_own(run.first().rec);
    lemma_follows(s, cpu, v, run, after, rec, left, Phase::Out, Some(stop), 0);
}

/// The premises on a stage A VP's pending events, and on a stage B VP's APIC side, can hold all along a run:
/// if nothing comes between two steps, hv-spec's VP has the events, or the side, that the first one left, and
/// so has hv, whose next plan or hold then finds them (`planned::lemma_taken`, `lemma_gave`, `Leg::found`).
/// Only after an exit that hv serves itself, which may be a flush, nothing is said of either (`Leg::leads`).
pub proof fn lemma_alone<B: ControlBlock>(leg: Leg<B>, next: Leg<B>)
    requires
        leg.goes(),
        !leg.ends(),
        !(leg.step is Served),
        leg.takes(next.s),
        next.from == leg.to,
        next.v == leg.v,
        next.side == leg.left(),
    ensures
        match next.side {
            Some(l) => sided(next.s.vp(next.v), l, next.from.left),
            None => next.s.vp(next.v).events == leg.leaves(),
        },
{
}

} // verus!
