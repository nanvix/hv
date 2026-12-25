// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What it means that hv-spec follows a VP's run (`super`): how a state holds the VP at a point of
//! the run (`at`), which steps of hv-spec's go with a step of the run (`Leg::takes`), what they need
//! besides (`Leg::given`), and that hv-spec goes along the whole list (`follows`).
//!
//! A stage B VP's record doesn't hold the VP's APIC side, which other CPUs write, too: its vLAPIC, its
//! pending events, and its activity. So a state holds the VP as its record does but for these
//! (`holds`), and what the VP has of them in the state is told apart (`sided`).

use vstd::prelude::*;

use hv_spec::abi::apic::vlapic_names;
use hv_spec::invariant::inv;
use hv_spec::prim::{CpuId, ROOT, VpRef};
use hv_spec::state::{Activity, Event, IrqSource, State, Vp};
use hv_spec::system::{Step as SpecStep, beside, runs};
use hv_virt::block::ControlBlock;

use crate::apic::history::LocalView;
use crate::apic::plan::spec::tied_view;
use crate::apic::regs::spec::side_regs;
use crate::child::requeued;
use crate::child::steps::{Phase, Point, Step, Steps};
use crate::record::Record;
use crate::vps::regs::spec::held;

verus! {

/// State `s` meets hv-spec's invariant. Opaque, so that only the proofs that need it unfold it.
#[verifier::opaque]
pub open spec fn sound(s: State) -> bool {
    inv(s)
}

/// CPU `cpu` runs child VP `v`, of a partition in stage B if `apic`, and in stage A otherwise, in
/// state `s`, which meets hv-spec's invariant.
pub open spec fn runs_child(s: State, cpu: CpuId, v: VpRef, apic: bool) -> bool {
    &&& sound(s)
    &&& s.cpus.contains_key(cpu)
    &&& s.cpus[cpu].mode is Child
    &&& s.running(cpu) == v
    &&& v.partition != ROOT
    &&& s.partitions[v.partition].apic == apic
}

/// State `s` holds VP `v` as record `rec` does, but for its registers, whatever its run state and its
/// request for the interrupt window, and but for what the record leaves to others: the VP's pending
/// events, which a stage A VP's slot keeps, and a stage B VP's activity, which is its APIC side's.
pub open spec fn holds_rest<B: ControlBlock>(s: State, v: VpRef, rec: Record<B>) -> bool {
    let x = s.vp(v);
    let view = rec.view(x.events);
    let activity = if rec.apic {
        x.activity
    } else {
        view.activity
    };
    x == Vp { run: x.run, window: x.window, regs: x.regs, activity, ..view }
}

/// State `s` holds VP `v` as record `rec` does (`holds_rest`), with its registers, but for a stage B
/// VP's vLAPIC (`vlapic_names`).
pub open spec fn holds<B: ControlBlock>(s: State, v: VpRef, rec: Record<B>) -> bool {
    let (x, regs) = (s.vp(v), held(rec, rec.limits.features));
    &&& holds_rest(s, v, rec)
    &&& if rec.apic {
        x.regs.remove_keys(vlapic_names()) == regs.remove_keys(vlapic_names())
    } else {
        x.regs == regs
    }
}

/// VP `x` has the tied APIC side `l`, and the PIC's vector `pic`, from 16, as its only PIC event, as
/// hv-spec's model of a stage B VP has them (`Record::view_b`): its vLAPIC's registers, its pending
/// events, and its activity.
pub open spec fn sided(x: Vp, l: LocalView, pic: Option<u8>) -> bool {
    let names = vlapic_names();
    &&& tied_view(l)
    &&& pic matches Some(v) ==> 16 <= v
    &&& x.regs.restrict(names) == side_regs(Map::empty(), l).restrict(names)
    &&& x.events == match pic {
        Some(v) => l.events.insert(Event { source: IrqSource::Pic, vector: v as nat }),
        None => l.events,
    }
    &&& x.activity == l.activity
}

/// State `s` holds VP `v`, which CPU `cpu` runs, as point `p` of its run does: out of an entry, as its
/// record holds it (`holds`); about to enter, with the plan's injection as its pending interruption,
/// as hv-spec's `Inject` leaves it; and at an exit, but for its registers, as long as hv's work for the
/// exit hasn't ended the run (`Own::Ends`), after which hv-spec's VP is idle. Opaque, so that what only
/// follows the list doesn't look into the VP.
#[verifier::opaque]
pub open spec fn at<B: ControlBlock>(s: State, cpu: CpuId, v: VpRef, p: Point<B>) -> bool {
    &&& runs_child(s, cpu, v, p.rec.apic)
    &&& match p.phase {
        Phase::Out => holds(s, v, p.rec),
        Phase::Planned { inject, carried } => {
            &&& holds(s, v, requeued(p.rec, inject, carried is Some))
            &&& p.rec.apic ==> s.vp(v).activity is Active
        },
        Phase::Exited { did, .. } => {
            &&& holds_rest(s, v, p.rec)
            &&& s.vp(v).activity is Active
            &&& !(did.own is Ends)
        },
    }
}

/// Steps `others`, none of which the VP on CPU `cpu` takes but perhaps an IPI that it sent
/// (`system::beside`), lead from `s` to `b`. A stage B VP's access to its ICR is a step of the run, and
/// each IPI that it asks for is one of these. That hv sends them, and no others, isn't said here: it's in
/// the contract of its send (`Directory::send_ipi`).
pub open spec fn between(s: State, others: Seq<SpecStep>, b: State, cpu: CpuId) -> bool {
    &&& runs(s, others, b)
    &&& forall|k: int| 0 <= k < others.len() ==> beside(#[trigger] others[k], cpu)
}

/// One step of a VP's run, `step`, from point `from` to point `to`, and the state `s` in which
/// hv-spec's own steps for it start, while CPU `cpu` runs the VP `v`, a stage B VP with APIC side
/// `side`.
pub ghost struct Leg<B> {
    pub step: Step<B>,
    pub from: Point<B>,
    pub to: Point<B>,
    pub s: State,
    pub cpu: CpuId,
    pub v: VpRef,
    pub side: Option<LocalView>,
}

/// Step `i` of the run, with hv-spec's steps for it from `s`.
pub open spec fn leg<B: ControlBlock>(
    run: Steps<B>,
    i: nat,
    s: State,
    cpu: CpuId,
    v: VpRef,
    side: Option<LocalView>,
) -> Leg<B> {
    let (step, to) = run.steps[i as int];
    Leg { step, from: run.at(i as int), to, s, cpu, v, side }
}

impl<B: ControlBlock> Leg<B> {
    /// The APIC side that the step's hold of the VP's lock found, or the one that the VP has, for a step
    /// without a hold.
    pub open spec fn found(self) -> Option<LocalView> {
        match self.step {
            Step::Planned(l) => if self.from.rec.apic {
                Some(l.planned.start)
            } else {
                None
            },
            Step::Untaken(u) => u.found.value(),
            Step::Probed(p) => p.found.value(),
            Step::Accessed(a) => a.found.value(),
            Step::Halted(_, d) => d.found.value(),
            _ => self.side,
        }
    }

    /// The VP whose lock the step's hold took, or this one, for a step without a hold.
    pub open spec fn locked(self) -> VpRef {
        match self.step {
            Step::Planned(l) => if self.from.rec.apic {
                l.planned.vp
            } else {
                self.v
            },
            Step::Untaken(u) => u.vp,
            Step::Probed(p) => p.vp,
            Step::Accessed(a) => a.vp,
            Step::Halted(_, d) => d.vp,
            _ => self.v,
        }
    }

    /// The APIC side that the step's hold left, or the one that the VP has, for a step without a hold.
    pub open spec fn left(self) -> Option<LocalView> {
        match self.step {
            Step::Planned(l) => if self.from.rec.apic {
                Some(l.planned.after)
            } else {
                None
            },
            Step::Untaken(u) => u.left.value(),
            Step::Probed(p) => p.found.value(),
            Step::Accessed(a) => a.left.value(),
            Step::Halted(_, d) => d.left.value(),
            _ => self.side,
        }
    }

    /// hv-spec's own steps for the run's step lead from `s` to `t`: none for the VP's run to its exit, whose
    /// `Run` is the exit's. The other steps' come next (#3034).
    #[verifier::opaque]
    pub open spec fn takes(self, t: State) -> bool {
        match self.step {
            Step::Ran(_) => t == self.s,
            _ => false,
        }
    }

    /// What hv-spec's own steps for the run's step need of `s`, and the run's list doesn't say.
    ///
    /// In stage B, the VP has an APIC side in hv-spec's state that hv's could be (`sided`), and where
    /// the step holds the VP's lock, that's the side that the hold found (`found`, `locked`). The
    /// run's other steps come next (#3034): until then, nothing helps there.
    #[verifier::opaque]
    pub open spec fn given(self) -> bool {
        let x = self.s.vp(self.v);
        &&& self.side is Some == self.from.rec.apic
        &&& self.side matches Some(l) ==> sided(x, l, self.from.left)
        &&& self.found() == self.side && self.locked() == self.v
        &&& self.step is Ran
    }

    /// hv-spec's steps return the CPU to the root: the run ends with this step, or hv's work for the exit
    /// called for a stop (`Own::Ends`), so that hv-spec's VP stops already, and the rest of the run only
    /// returns: at a HLT that doesn't wake the VP, and at an EOI that goes to the VMM's IOAPIC.
    pub open spec fn ends(self) -> bool {
        self.step.stop() is Some || (self.to.phase matches Phase::Exited { did, .. }
            && did.own is Ends)
    }

    /// hv-spec's state holds the VP as the point that the run's step starts from does, and the step
    /// has its fact.
    pub open spec fn starts(self) -> bool {
        at(self.s, self.cpu, self.v, self.from) && self.step.ok(self.from, self.to)
    }

    /// The VP `x`, idle, is as the run's end leaves it: as the record holds it, in stage A with its
    /// pending events, and in stage B with the APIC side that the step left, and the run page's PIC
    /// vector, but shut down where the exit shut it down, which the side doesn't say. For an EOI's end,
    /// nothing is said of the registers outside the vLAPIC (#2784).
    ///
    /// The record's XSAVE area and switched MSRs are the ones from before the run. The VP changes them
    /// without an exit, and the host saves them only after the run (`dispatch::ran::saved`), so the next
    /// dispatch doesn't start where this run ends yet (#3034).
    pub open spec fn end(self, x: Vp) -> bool {
        match self.left() {
            None => x == self.to.rec.view(x.events),
            Some(l) => {
                let y = self.to.rec.view_b(l, self.to.left);
                if self.step is Shut || self.step is Reflected {
                    x == Vp { activity: Activity::Shutdown, ..y }
                } else if self.step is Accessed {
                    x == Vp { regs: x.regs, ..y } && sided(x, l, self.to.left)
                } else {
                    x == y
                }
            },
        }
    }

    /// State `t` holds the VP as the point that the run's step leads to does, in stage B with the APIC
    /// side that the step left, or if the run ends there, idle, as the run's end has it. An exit that hv
    /// serves itself may be a flush, during whose wait the side changes, so nothing is said of it.
    pub open spec fn leads(self, t: State) -> bool {
        if self.ends() {
            self.end(t.vp(self.v))
        } else {
            &&& at(t, self.cpu, self.v, self.to)
            &&& !(self.step is Served) ==> (self.left() matches Some(l) ==> sided(
                t.vp(self.v),
                l,
                self.to.left,
            ))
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
/// run's step `i` needs is given then (`Leg::given`), in stage B with the VP's APIC side `side`,
/// hv-spec has steps for it (`Leg::takes`), and wherever they lead, it follows the rest of the run, or
/// if the run ends there, the VP is idle, as the run's end leaves it (`Leg::leads`).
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
    &&& i < run.steps.len() ==> forall|others: Seq<SpecStep>, b: State, side: Option<LocalView>|
        #![trigger between(s, others, b, cpu), leg(run, i, b, cpu, v, side)]
        between(s, others, b, cpu) && leg(run, i, b, cpu, v, side).given() ==> {
            let leg = leg(run, i, b, cpu, v, side);
            &&& exists|t: State| #[trigger] leg.takes(t)
            &&& forall|t: State| #[trigger]
                leg.takes(t) ==> leg.leads(t) && (!leg.ends() ==> follows(t, cpu, v, run, i + 1))
        }
}

} // verus!
