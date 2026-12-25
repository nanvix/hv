// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What it means that hv-spec follows a VP's run (`super`): how a state holds the VP at a point of
//! the run (`at`), which steps of hv-spec's go with a step of the run (`Leg::takes`), what they need
//! besides (`Leg::given`), and that hv-spec goes along the whole list (`follows`).

use vstd::prelude::*;

use hv_spec::exit::{Exit, ExitInfo as Report};
use hv_spec::invariant::inv;
use hv_spec::prim::{CpuId, ROOT, VpRef};
use hv_spec::state::{Event, State, Vp};
use hv_spec::system::{Step as SpecStep, elsewhere, next, runs};
use hv_virt::block::ControlBlock;
use hv_virt::event::spec::{delivers, without_pic};

use crate::apic::plan::spec::fresh;
use crate::child::requeued;
use crate::child::steps::{Phase, Point, Step, Steps};
use crate::record::Record;

verus! {

/// State `s` meets hv-spec's invariant. Opaque, so that only the proofs that need it unfold it.
#[verifier::opaque]
pub open spec fn sound(s: State) -> bool {
    inv(s)
}

/// CPU `cpu` runs child VP `v`, of a partition in stage A, in state `s`, which meets hv-spec's
/// invariant.
pub open spec fn runs_child(s: State, cpu: CpuId, v: VpRef) -> bool {
    &&& sound(s)
    &&& s.cpus.contains_key(cpu)
    &&& s.cpus[cpu].mode is Child
    &&& s.running(cpu) == v
    &&& v.partition != ROOT
    &&& !s.partitions[v.partition].apic
}

/// State `s` holds VP `v` as the view of record `rec` has it, with the pending events that the VP
/// has in `s`, whatever its run state and its request for the interrupt window.
pub open spec fn holds<B: ControlBlock>(s: State, v: VpRef, rec: Record<B>) -> bool {
    let vp = s.vp(v);
    vp == Vp { run: vp.run, window: vp.window, ..rec.view(vp.events) }
}

/// State `s` holds VP `v`, a stage A VP that CPU `cpu` runs, as point `p` of its run does: out of an
/// entry, as its record holds it (`holds`); about to enter, with the plan's injection as its pending
/// interruption, as hv-spec's `Inject` leaves it; and at an exit, but for its registers. Opaque, so
/// that what only follows the list doesn't look into the VP.
#[verifier::opaque]
pub open spec fn at<B: ControlBlock>(s: State, cpu: CpuId, v: VpRef, p: Point<B>) -> bool {
    &&& runs_child(s, cpu, v)
    &&& !p.rec.apic
    &&& match p.phase {
        Phase::Out => holds(s, v, p.rec),
        Phase::Planned { inject, carried } => holds(s, v, requeued(p.rec, inject, carried is Some)),
        Phase::Exited { .. } => {
            let vp = s.vp(v);
            &&& vp == Vp { run: vp.run, window: vp.window, regs: vp.regs, ..p.rec.view(vp.events) }
            &&& vp.activity is Active
        },
    }
}

/// Steps `others`, none of which the VP on CPU `cpu` takes (`system::elsewhere`), lead from `s` to
/// `b`.
pub open spec fn between(s: State, others: Seq<SpecStep>, b: State, cpu: CpuId) -> bool {
    &&& runs(s, others, b)
    &&& forall|k: int| 0 <= k < others.len() ==> elsewhere(#[trigger] others[k], cpu)
}

/// One step of a VP's run, `step`, from point `from` to point `to`, and the state `s` in which
/// hv-spec's own steps for it start, while CPU `cpu` runs the VP `v`.
pub ghost struct Leg<B> {
    pub step: Step<B>,
    pub from: Point<B>,
    pub to: Point<B>,
    pub s: State,
    pub cpu: CpuId,
    pub v: VpRef,
}

/// Step `i` of the run, with hv-spec's steps for it from `s`.
pub open spec fn leg<B: ControlBlock>(run: Steps<B>, i: nat, s: State, cpu: CpuId, v: VpRef) -> Leg<
    B,
> {
    let (step, to) = run.steps[i as int];
    Leg { step, from: run.at(i as int), to, s, cpu, v }
}

impl<B: ControlBlock> Leg<B> {
    /// The VP takes hv-spec's exit `x`, with report `m`, from `b` to `t`. Opaque, so that only the proofs
    /// that take a step apart look into hv-spec's.
    #[verifier::opaque]
    pub open spec fn exits(self, b: State, t: State, x: Exit, m: Report) -> bool {
        next(b, t, SpecStep::Exit { cpu: self.cpu, exit: x, info: m })
    }

    /// hv-spec's own steps for the run's step lead from `s` to `t`:
    /// - for a plan, `Inject` of the event that it took fresh, or none;
    /// - for the VP's run to its exit, none: its `Run` is the exit's;
    /// - for hv's own return, `Exit::Yield`.
    #[verifier::opaque]
    pub open spec fn takes(self, t: State) -> bool {
        let (s, cpu) = (self.s, self.cpu);
        match self.step {
            Step::Planned(l) => match fresh(l.planned_a.redo, l.planned_a.inject) {
                Some(i) => exists|e: Event| #[trigger]
                    next(s, t, SpecStep::Inject { cpu, event: e }) && delivers(i, e),
                None => t == s,
            },
            Step::Ran | Step::PicBack(_) => t == s,
            Step::Yield(_) => exists|m: Report| #[trigger] self.exits(s, t, Exit::Yield, m),
            _ => false,
        }
    }

    /// What hv-spec's own steps for the run's step need of `s`, and the run's list doesn't say:
    /// - for a plan, that the events that hv's snapshot read are the VP's pending ones, on the word
    ///   of hv's DispatchVp glue (#3030);
    /// - for an exit (#3034's next parts), for an event that goes back to the VP's slot (#3030), for
    ///   what only a stage B VP's run does, and where hv stops the machine, nothing helps: hv-spec's
    ///   steps end there.
    #[verifier::opaque]
    pub open spec fn given(self) -> bool {
        match self.step {
            Step::Planned(l) => {
                &&& self.s.vp(self.v).events == l.planned_a.words.events
                &&& l.planned_a.quiet
                &&& without_pic(self.s.vp(self.v).events)
            },
            Step::Ran | Step::PicBack(_) | Step::Yield(_) => true,
            _ => false,
        }
    }

    /// hv-spec's state holds the VP as the point that the run's step starts from does, and the step
    /// has its fact.
    pub open spec fn starts(self) -> bool {
        at(self.s, self.cpu, self.v, self.from) && self.step.ok(self.from, self.to)
    }

    /// State `t` holds the VP as the point that the run's step leads to does, or if the run ends with
    /// that step, idle, as the record that the run returns holds it.
    pub open spec fn leads(self, t: State) -> bool {
        if self.step.stop() is Some {
            t.vp(self.v) == self.to.rec.view(t.vp(self.v).events)
        } else {
            at(t, self.cpu, self.v, self.to)
        }
    }

    /// hv-spec has steps for the run's step (`takes`), and wherever they lead, it's where the run's
    /// step does (`leads`).
    pub open spec fn goes(self) -> bool {
        &&& exists|t: State| #[trigger] self.takes(t)
        &&& forall|t: State| #[trigger] self.takes(t) ==> self.leads(t)
    }
}

/// hv-spec follows a VP's run on CPU `cpu`, from its step `i` on, from state `s`, which holds the VP
/// as the run does there (`at`). Whatever steps come from elsewhere first (`between`), and if what the
/// run's step `i` needs is given then (`Leg::given`), hv-spec has steps for it (`Leg::takes`), and
/// wherever they lead, it follows the rest of the run, or if the run ends with that step, the VP is
/// idle, as the record that the run returns holds it (`Leg::leads`).
pub open spec fn follows<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    v: VpRef,
    run: Steps<B>,
    i: nat,
) -> bool
    decreases run.steps.len() - i,
{
    &&& at(s, cpu, v, run.at(i as int))
    &&& i < run.steps.len() ==> forall|others: Seq<SpecStep>, b: State| #[trigger]
        between(s, others, b, cpu) && leg(run, i, b, cpu, v).given() ==> {
            let leg = leg(run, i, b, cpu, v);
            &&& exists|t: State| #[trigger] leg.takes(t)
            &&& forall|t: State| #[trigger]
                leg.takes(t) ==> if leg.step.stop() is Some {
                    leg.leads(t)
                } else {
                    follows(t, cpu, v, run, i + 1)
                }
        }
}

} // verus!
