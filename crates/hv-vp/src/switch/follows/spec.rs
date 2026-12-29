// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What it means that hv-spec follows a VP's run (`super`): how a state holds the VP at a point of
//! the run (`at`), which steps of hv-spec's go with a step of the run (`Leg::takes`), what they need
//! besides (`Leg::given`), and that hv-spec goes along the whole list (`follows`).
//!
//! A stage B VP's record doesn't hold the VP's APIC side, which other CPUs write, too: its vLAPIC, its
//! pending events, and its activity. So a state holds the VP as its record does but for these
//! (`holds`), and what the VP has of them in the state is told apart (`sided`).
//!
//! Each record here has the XSAVE area and the switched MSRs that the CPU holds of the VP, and not the ones
//! that the run's record has from before the run (`super::live`).

use vstd::prelude::*;

use hv_abi_verus::policy::{MSR_GUEST_OS_ID, MSR_HYPERCALL};
use hv_spec::abi::apic::vlapic_names;
use hv_spec::exit::flush::child_call;
use hv_spec::exit::{
    ApicAccess, Exit, ExitInfo as Report, can_take, eoi_broadcast, handled, mov_rights, outranks,
    refusable, to_root,
};
use hv_spec::invariant::inv;
use hv_spec::prim::{CpuId, ROOT, Regs, VpRef};
use hv_spec::state::{Activity, Backend, Event, IrqSource, Partition, State, Vp};
use hv_spec::system::{Step as SpecStep, beside, next, runs};
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::event::spec::delivers;

use super::live::{live, live_point, live_step, on_cpu};
use crate::apic::access::spec::{page_gpa, side_result};
use crate::apic::halt::Halt as HvHalt;
use crate::apic::history::LocalView;
use crate::apic::plan::spec::{fresh, tied_view};
use crate::apic::regs::spec::side_regs;
use crate::child::steps::{Asked, Phase, Point, Step, Steps, ran};
use crate::child::{Accessed, Served, concluded, requeued, spec_is_pic, spec_keep};
use crate::directory::events::spec::vector_of;
use crate::record::Record;
use crate::switch::answered::answered_as;
use crate::switch::effected::modeled;
use crate::switch::flushed::flush_run;
use crate::switch::forwarded::{grounds, is_exit};
use crate::switch::halt::model_halt;
use crate::switch::reflected::uncut;
use crate::switch::serving;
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
/// exit hasn't ended the run (`Own::Ends`), after which hv-spec's VP is idle. Once hv did its work
/// there (`worked`), hv-spec's VP has its registers, too, as the exit's end leaves them (`ended`).
/// Opaque, so that what only follows the list doesn't look into the VP.
#[verifier::opaque]
pub open spec fn at<B: ControlBlock>(s: State, cpu: CpuId, v: VpRef, p: Point<B>) -> bool {
    &&& runs_child(s, cpu, v, p.rec.apic)
    &&& match p.phase {
        Phase::Out => holds(s, v, p.rec),
        Phase::Planned { plan, carried, .. } => {
            &&& holds(s, v, requeued(p.rec, plan.inject, carried is Some))
            &&& p.rec.apic ==> s.vp(v).activity is Active
        },
        Phase::Exited { did, .. } => {
            &&& holds_rest(s, v, p.rec)
            &&& s.vp(v).activity is Active
            &&& !(did.own is Ends)
            &&& worked(p) ==> forall|rec: Record<B>| #[trigger] ended(p, rec) ==> holds(s, v, rec)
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

/// How hv-spec takes an exit that hv serves itself.
pub ghost enum Way {
    /// As this exit, which has a step of its own: CPUID, a synthetic MSR's, or a call that fails.
    Own(Exit),
    /// As a child's flush with this input: hv-spec's call leads to `begun`, the steps `others` from
    /// elsewhere lead to `waited` while hv waits for the flush's targets, and `FlushDone` ends it. In
    /// stage B, the VP has the APIC side `side` where the wait ends.
    Flush {
        input: Option<Seq<u8>>,
        begun: State,
        others: Seq<SpecStep>,
        waited: State,
        side: Option<LocalView>,
    },
    /// As this exit, which hv-spec's `exit::handled` handles.
    Handled(Exit),
}

/// One step of a VP's run, `step`, from point `from` to point `to`, with what the CPU holds of the VP in
/// their records (`live`), and the state `s` in which hv-spec's own steps for it start, while CPU `cpu`
/// runs the VP `v`, a stage B VP with APIC side `side`.
pub ghost struct Leg<B> {
    pub step: Step<B>,
    pub from: Point<B>,
    pub to: Point<B>,
    pub s: State,
    pub cpu: CpuId,
    pub v: VpRef,
    pub side: Option<LocalView>,
}

/// Point `i` of the run, with what the CPU holds of the VP there, `after(j)` after its run to an exit
/// that ended at point `j` (`on_cpu`).
pub open spec fn point<B: ControlBlock>(
    run: Steps<B>,
    after: spec_fn(nat) -> Record<B>,
    i: nat,
) -> Point<B> {
    live_point(run.at(i as int), on_cpu(run, after, i))
}

/// Step `i` of the run, with what the CPU holds of the VP (`point`), and with hv-spec's steps for it from
/// `s`.
pub open spec fn leg<B: ControlBlock>(
    run: Steps<B>,
    after: spec_fn(nat) -> Record<B>,
    i: nat,
    s: State,
    cpu: CpuId,
    v: VpRef,
    side: Option<LocalView>,
) -> Leg<B> {
    let (step, to) = run.steps[i as int];
    let c = on_cpu(run, after, i + 1);
    let step = live_step(step, c);
    Leg { step, from: point(run, after, i), to: live_point(to, c), s, cpu, v, side }
}

/// The record that an exit at point `p` leaves before hv handles it: with the delivery to redo that it
/// cut short, or else the one that its entry held back, marked the PIC's if it's the vector that the
/// entry carried, as `child::steps::none_lost` has it.
pub open spec fn kept<B: ControlBlock>(p: Point<B>) -> Record<B> {
    match p.phase {
        Phase::Exited { info, held, carried, .. } => {
            let redo = spec_keep(info.interrupted, held);
            Record { redo, redo_pic: spec_is_pic(redo, carried), ..p.rec }
        },
        _ => p.rec,
    }
}

/// The event that a stage A VP's slot keeps for `i`, an NMI or an external interrupt: its VMM's, as all of
/// the slot's events are (`events::spec::standing`).
pub open spec fn vmms(i: Injection) -> Event {
    Event { source: IrqSource::Vmm, vector: vector_of(i) }
}

/// Point `p` is at a stage B VP's exit for which hv did its work, and after which the VP runs on: a
/// HLT that hv completed, or an access to its vLAPIC, by an x2APIC MSR, by CR8 or at the xAPIC
/// page, that hv completed or that faults. hv-spec's VP has the registers that the exit's end
/// leaves there (`at`).
pub open spec fn worked<B: ControlBlock>(p: Point<B>) -> bool {
    p.phase matches Phase::Exited { did, .. } && (did.own is Done || did.own is Faulted)
}

/// Record `rec` is one that the end of the exit at point `p` leaves, as `child::steps::finished`
/// has it: hv concluded the exit's handling as its work left it (`child::concluded`), and marked
/// the delivery to redo the PIC's if it's the vector that the entry carried.
pub open spec fn ended<B: ControlBlock>(p: Point<B>, rec: Record<B>) -> bool {
    p.phase matches Phase::Exited { info, held, carried, did } && {
        &&& concluded(
            p.rec,
            Record { redo_pic: p.rec.redo_pic, ..rec },
            info,
            held,
            did.own.handled(),
        )
        &&& rec.redo_pic == spec_is_pic(rec.redo, carried)
    }
}

/// hv-spec's VP may make access `a` in state `s`, as `stage_b::access::lemma_access_b` asks: an
/// access to the xAPIC page is the exit's, at an address that the VP's partition doesn't map for the
/// MOV. hv asks its host for that (`Host::spurious`), and an answer is the host's word.
pub open spec fn may_access<B: ControlBlock>(a: Accessed<B>, s: State) -> bool {
    let info = a.rec.block.exit_report();
    a.op matches ApicAccess::Page { mov, .. } ==> {
        let (gpa, m) = (info.guest_physical_address, s.aspace(a.vp.partition));
        &&& gpa == page_gpa(a.access)
        &&& !(m.contains_key(gpa / 4096) && mov_rights(mov).within(m[gpa / 4096].perms))
    }
}

/// The host's answers `a` at an exit of a VP of partition `part`, which the run logs (`Step::Asked`),
/// are the partition's, on the word of hv's DispatchVp glue: whether the MSR policy covers the MSR that
/// hv asks about (`Host::covered`); for a VMCALL, whether it covers the guest OS ID MSR, and then the
/// hypercall MSR; while hv keeps the page, the hypercall MSR (`Host::page_read`); and for a call that
/// hv asks the hypercall policy about, whether the policy lists it (`Host::fast_call`).
pub open spec fn answered_by(part: Partition, a: Asked) -> bool {
    let msrs = part.policy.msrs;
    &&& a.asks_msr() ==> a.covered == msrs.contains(a.exit->Msr_msr as nat)
    &&& a.exit is Hypercall ==> {
        &&& a.os == msrs.contains(MSR_GUEST_OS_ID as nat)
        &&& a.os ==> a.hc == msrs.contains(MSR_HYPERCALL as nat)
        &&& a.keeps() ==> a.page as nat == part.hypercall_page.msr
        &&& a.listing() ==> a.listed == part.hypercall_policy.contains(a.code as nat)
    }
}

impl<B: ControlBlock> Leg<B> {
    /// The registers that the VP has once it ran to the ones that record `rec` holds, with its vLAPIC
    /// as its APIC side has it, which only hv changes.
    pub open spec fn regs(self, rec: Record<B>) -> Regs {
        let regs = held(rec, rec.limits.features);
        match self.side {
            Some(l) => side_regs(regs, l),
            None => regs,
        }
    }

    /// `s` once the VP ran to the registers that record `rec` holds.
    pub open spec fn ran(self, rec: Record<B>) -> State {
        self.s.with_vp(self.v, Vp { regs: self.regs(rec), ..self.s.vp(self.v) })
    }

    /// hv-spec's `Run` of the VP leads from `s` to `ran`. Opaque, as `exits` is, so that only the proofs
    /// that take a step apart look into hv-spec's.
    #[verifier::opaque]
    pub open spec fn runs(self, rec: Record<B>) -> bool {
        next(self.s, self.ran(rec), SpecStep::Run { cpu: self.cpu, regs: self.regs(rec) })
    }

    /// The VP takes hv-spec's exit `x`, with report `m`, from `b` to `t`.
    #[verifier::opaque]
    pub open spec fn exits(self, b: State, t: State, x: Exit, m: Report) -> bool {
        next(b, t, SpecStep::Exit { cpu: self.cpu, exit: x, info: m })
    }

    /// hv-spec's `Expire` of the VP's timer leads from `a` to `b`, and leaves the VP the APIC side `l`,
    /// or no step, if the timer wasn't due (`same`).
    pub open spec fn expires(self, a: State, b: State, same: bool, l: LocalView) -> bool {
        if same {
            b == a
        } else {
            next(
                a,
                b,
                SpecStep::Expire { vp: self.v, apic: l.apic, deadline: l.deadline, count: l.count },
            )
        }
    }

    /// hv-spec's `Inject` of an event that `i` delivers, the PIC's if `pic`, leads from `a` to `b`, or
    /// no step, if there's none.
    pub open spec fn injects(self, a: State, b: State, i: Option<Injection>, pic: bool) -> bool {
        match i {
            Some(i) => exists|e: Event|
                {
                    &&& #[trigger] next(a, b, SpecStep::Inject { cpu: self.cpu, event: e })
                    &&& delivers(i, e)
                    &&& (e.source is Pic) == pic
                },
            None => b == a,
        }
    }

    /// hv-spec takes the exit that hv served itself, as `x` says, in this `way` from `b`, where the VP
    /// ran to the exit, to `t`: with the answer that hv gave the VP (`answered_as`), or as hv-spec's
    /// exit of hv's (`modeled`). Opaque, as `exits` is.
    ///
    /// For a call, `answered_as` takes it that the XMMs that hv read for it (`Host::xmm`) are the ones that
    /// the CPU holds of the VP, on the word of hv's DispatchVp glue.
    #[verifier::opaque]
    pub open spec fn serves(self, x: Served<B>, b: State, t: State, way: Way) -> bool {
        let (e, m) = (x.exited, x.exited.report());
        let regs = b.vp(self.v).regs;
        match way {
            Way::Own(y) => {
                &&& self.exits(b, t, y, m)
                &&& y is Cpuid || y is Msr || y is FastCall
                &&& y matches Exit::FastCall { input } ==> child_call(regs, input) is Failed
                &&& answered_as(b, self.v, y, e, x.calls, x.read)
            },
            Way::Flush { input, begun, others, waited, side } => {
                &&& flush_run(b, begun, others, waited, t, self.cpu, input, m, m)
                &&& child_call(regs, input) is Flush
                &&& answered_as(b, self.v, Exit::FastCall { input }, e, x.calls, x.read)
                &&& side is Some == e.ran.apic
                &&& side matches Some(l) ==> sided(waited.vp(self.v), l, self.from.left)
            },
            Way::Handled(y) => {
                &&& self.exits(b, t, y, m)
                &&& t == handled(b, self.v, y, m)
                &&& modeled(e.info, x.calls, e.ran.apic, y)
            },
        }
    }

    /// The APIC side that the step's hold of the VP's lock found, or the one that the VP has, for a step
    /// without a hold.
    pub open spec fn found(self) -> Option<LocalView> {
        match self.step {
            Step::Planned(l, _) => if self.from.rec.apic {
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
            Step::Planned(l, _) => if self.from.rec.apic {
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
            Step::Planned(l, _) => if self.from.rec.apic {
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

    /// hv-spec's `Inject` for a stage A VP's plan may come in `s`: the VP has the events pending that hv read
    /// in its slot (`HeldBus::snapshot`), and perhaps others that its VMM asserted since, none of which it can
    /// take that goes before the one that the plan takes fresh (`planned::lemma_since`).
    pub open spec fn since(self) -> bool {
        let (x, a) = (self.s.vp(self.v), self.step->Planned_0.planned_a);
        &&& a.words.events.subset_of(x.events)
        &&& forall|f: Event| #[trigger]
            x.events.contains(f) && !a.words.events.contains(f) ==> {
                &&& f.source is Vmm
                &&& fresh(a.redo, a.inject) matches Some(i) ==> !(can_take(x.regs, x.activity, f)
                    && outranks(f, vmms(i)))
            }
    }

    /// What hv's DispatchVp glue links a stage A VP's plan to in `s`, the state of hv-spec's `Inject`: for a
    /// plan that takes an event fresh, the write that takes it, so the VP has the events pending that the
    /// write found in its slot (`HeldBus::take`); for one that takes none, the VP has the events that hv read
    /// there, and perhaps others that its VMM asserted since (`since`).
    pub open spec fn at_take(self) -> bool {
        match self.step->Planned_0.planned_a.taken {
            Some((found, _)) => self.s.vp(self.v).events == found.value().events,
            None => self.since(),
        }
    }

    /// The events that the step leaves a stage A VP pending: the ones that it had, but the one that a plan
    /// takes fresh, or with the one that hv gives back.
    pub open spec fn leaves(self) -> Set<Event> {
        let events = self.s.vp(self.v).events;
        match self.step {
            Step::Planned(l, _) => match fresh(l.planned_a.redo, l.planned_a.inject) {
                Some(i) => events.remove(vmms(i)),
                None => events,
            },
            Step::Given(g) => events.insert(vmms(g.injection)),
            _ => events,
        }
    }

    /// At the exit where the step starts, hv only read that the vLAPIC claims the page at which the VP
    /// faulted, and did no access (`Own::Claimed`): the vLAPIC may no longer have claimed it by then.
    pub open spec fn claimed(self) -> bool {
        self.from.phase matches Phase::Exited { did, .. } && did.own is Claimed
    }

    /// The host's answers at the exit where the step starts, if hv asked them, are the VP's
    /// partition's in `s` (`answered_by`).
    pub open spec fn answered(self) -> bool {
        self.from.phase matches Phase::Exited { did, .. } && did.asked matches Some(a)
            ==> answered_by(self.s.partitions[self.v.partition], a)
    }

    /// hv-spec's own steps for the run's step lead from `s` to `t`:
    /// - for a plan, a due timer's `Expire`, for a stage B VP, and `Inject` of the event that it took
    ///   fresh, if any;
    /// - for the VP's run to its exit, none: its `Run` is the exit's; and none where hv only looks
    ///   whether the vLAPIC claims a page;
    /// - for an event that goes back, `Untake`; for the PIC's, only where the run page takes it;
    /// - for an exit, `Run` to the registers that the record holds there, and hv-spec's own exit, two
    ///   for an exception that shuts the VP down, or none for an exit after which the VP just runs on;
    ///   at a HLT, a due timer's `Expire` comes in between;
    /// - for the end of an exit for which hv did its work under a stage B VP's lock (`steps::finished`),
    ///   none, `Exit::Yield` if the run ends there as hv's own return, or, where hv did no access to a page
    ///   that the vLAPIC claimed (`claimed`), `Run`, since the VP makes its access again;
    /// - for hv's own return, `Exit::Yield`, and where its checks refused the entry, `Exit::EntryRefused`.
    #[verifier::opaque]
    pub open spec fn takes(self, t: State) -> bool {
        let (s, cpu, apic) = (self.s, self.cpu, self.from.rec.apic);
        match self.step {
            Step::Planned(l, _) => if apic {
                let (p, i) = (l.planned, fresh(l.planned.redo, l.planned.plan.inject));
                exists|m: State| #[trigger]
                    self.expires(s, m, p.same, p.before) && self.injects(m, t, i, p.from)
            } else {
                self.injects(s, t, fresh(l.planned_a.redo, l.planned_a.inject), false)
            },
            Step::Ran(_) | Step::Asked(_) | Step::Probed(_) => t == s,
            Step::Untaken(u) => next(s, t, SpecStep::Untake { cpu, event: u.event }),
            Step::Given(g) => next(s, t, SpecStep::Untake { cpu, event: vmms(g.injection) }),
            Step::PicBack(b) => if apic && b.displaced() && (b.left is None || b.left
                == b.carried) {
                let event = Event { source: IrqSource::Pic, vector: b.carried->Some_0 as nat };
                next(s, t, SpecStep::Untake { cpu, event })
            } else {
                t == s
            },
            Step::Accessed(a) => if a.outcome is Unclaimed {
                t == s
            } else {
                let result = side_result(a.outcome, a.left.value()->Some_0);
                let x = Exit::Apic { op: a.op, result, tsc: a.tsc as nat };
                &&& self.runs(kept(self.from))
                &&& self.exits(self.ran(kept(self.from)), t, x, a.rec.block.exit_report())
            },
            Step::Halted(h, d) => {
                let (b, same) = (self.ran(kept(self.from)), d.read.key() == d.found.key());
                let x = Exit::StageBHlt { decision: model_halt(d.decision->Some_0) };
                &&& self.runs(kept(self.from))
                &&& exists|m: State| #[trigger]
                    self.expires(b, m, same, d.read.value()->Some_0) && self.exits(
                        m,
                        t,
                        x,
                        h.report(),
                    )
            },
            Step::Passed(e) => self.runs(e.rec) && t == self.ran(e.rec),
            Step::Forwarded(e, _) => {
                let (b, m) = (self.ran(e.at()), e.report());
                &&& self.runs(e.at())
                &&& exists|x: Exit| #[trigger]
                    self.exits(b, t, x, m) && is_exit(apic, e.info.exit, x) && t == to_root(
                        b,
                        cpu,
                        x,
                        m,
                    )
            },
            Step::Shut(e) => {
                &&& self.runs(e.rec)
                &&& self.exits(self.ran(e.rec), t, Exit::TripleFault, e.report())
            },
            Step::Reflected(e) => {
                let (b, m) = (self.ran(e.ran), e.report());
                let u = handled(b, self.v, Exit::Local, m);
                &&& self.runs(e.ran)
                &&& self.exits(b, u, Exit::Local, m)
                &&& self.exits(u, t, Exit::TripleFault, uncut(m))
            },
            Step::Served(x) => if x.exited.info.exit is Exception {
                let ran = x.exited.ran;
                self.runs(ran) && self.exits(self.ran(ran), t, Exit::Local, x.exited.report())
            } else {
                let b = self.ran(x.exited.at());
                self.runs(x.exited.at()) && exists|way: Way| #[trigger] self.serves(x, b, t, way)
            },
            Step::Yield(..) => exists|m: Report| #[trigger] self.exits(s, t, Exit::Yield, m),
            Step::Refused => exists|m: Report| #[trigger] self.exits(s, t, Exit::EntryRefused, m),
            Step::Finished(stop) => if self.claimed() {
                self.runs(self.to.rec) && t == self.ran(self.to.rec)
            } else if stop is None {
                t == s
            } else {
                exists|m: Report| #[trigger] self.exits(s, t, Exit::Yield, m)
            },
            Step::Halt(..) => false,
        }
    }

    /// What hv-spec's own steps for the run's step need of `s`, and the run's list doesn't say.
    ///
    /// For a stage A VP's plan, the VP has the events pending that hv's write found in its slot, where the plan
    /// takes one fresh, and otherwise those that hv read there, and perhaps others that came in since, on the
    /// word of hv's DispatchVp glue (`at_take`). In stage B, the VP has an APIC side in hv-spec's state that hv's
    /// could be (`sided`), and where the step holds the VP's lock, that's the side that the hold found (`found`,
    /// `locked`). Besides that:
    /// - for an access to the vLAPIC, hv-spec's VP may make it (`may_access`);
    /// - for a stage B VP's HLT, the window that the VMM asks for in the run page is hv-spec's;
    /// - at an exit where hv asked the host where it goes, the answers are the VP's partition's, on the
    ///   word of hv's DispatchVp glue (`answered`). From them, the run's log gives the grounds on which
    ///   hv forwards an MSR's access or a VMCALL, or serves either itself (`super::told`);
    /// - for a nested fault that hv forwards, hv-spec's state has the grounds on which hv forwards it, as
    ///   the host told the run (`switch::forwarded::grounds`): its space doesn't allow the access
    ///   (`Host::spurious`), or the processor refuses the address;
    /// - for an exit that hv serves, what hv read of the host to answer it is the model's, on the word of
    ///   hv's DispatchVp glue (`switch::serving::values`). The platform's backend is the one of the host;
    /// - for a call that hv serves, the VP waits for no flush already (`switch::serving::unwaiting`): hv
    ///   ends each one before the VP runs on, which is the run's code, and not the host's word (#2820);
    /// - for a call that flushes, hv-spec has steps from elsewhere while hv waits for its targets, and they
    ///   lead to where the wait ends (#2820);
    /// - for an entry that hv's checks refused, hv-spec lets hv refuse the VP (`exit::refusable`), as
    ///   `switch::refused::lemma_refusable` shows from what the run says of its checks
    ///   (`child::turned_away`), on a platform that enters no state that they don't admit.
    ///
    /// Where hv stops the machine, nothing helps: hv-spec's steps end there.
    #[verifier::opaque]
    pub open spec fn given(self) -> bool {
        let (x, apic) = (self.s.vp(self.v), self.from.rec.apic);
        &&& self.side is Some == apic
        &&& self.side matches Some(l) ==> sided(x, l, self.from.left)
        &&& self.found() == self.side && self.locked() == self.v
        &&& !apic && self.step is Planned ==> self.at_take()
        &&& self.answered()
        &&& match self.step {
            Step::Accessed(a) => a.outcome is Unclaimed || may_access(a, self.s),
            Step::Halted(_, d) => d.window == x.window,
            Step::Forwarded(e, _) => e.info.exit is NestedFault ==> grounds(
                self.ran(e.at()),
                self.cpu,
                e.info.exit,
            ),
            Step::Served(y) => {
                let b = self.ran(y.exited.at());
                &&& y.syscfg == (self.s.platform.backend == Backend::Svm)
                &&& serving::values(b, self.cpu, y)
                &&& serving::unwaiting(b, self.v, y)
                &&& serving::flushes(b, self.v, y) ==> exists|t: State| #[trigger] self.takes(t)
            },
            Step::Refused => refusable(self.s, self.v),
            Step::Planned(..)
            | Step::Ran(_)
            | Step::Asked(_)
            | Step::Passed(_)
            | Step::Finished(_) => true,
            Step::Untaken(_) | Step::Given(_) | Step::PicBack(_) | Step::Probed(_) => true,
            Step::Shut(_) | Step::Reflected(_) | Step::Yield(..) => true,
            Step::Halt(..) => false,
        }
    }

    /// hv-spec's steps return the CPU to the root: the run ends with this step, or hv's work for the exit
    /// called for a stop (`Own::Ends`), so that hv-spec's VP stops already, and the rest of the run only
    /// returns (`super::tail::lemma_tail`): at a HLT that doesn't wake the VP, and at an EOI that goes to
    /// the VMM's IOAPIC.
    pub open spec fn ends(self) -> bool {
        self.step.stop() is Some || (self.to.phase matches Phase::Exited { did, .. }
            && did.own is Ends)
    }

    /// hv-spec's state holds the VP as the point that the run's step starts from does, and the step
    /// has its fact. The VP's run to its exit has its own but for what the CPU holds of the VP, which the
    /// VP changes meanwhile.
    pub open spec fn starts(self) -> bool {
        &&& at(self.s, self.cpu, self.v, self.from)
        &&& if self.step is Ran {
            ran(Point { rec: live(self.from.rec, self.to.rec), ..self.from }, self.to)
        } else {
            self.step.ok(self.from, self.to)
        }
    }

    /// The VP `x`, idle, is as the run's end leaves it: as the record holds it, in stage A with its
    /// pending events (`leaves`), and in stage B with the APIC side that the step left, and the run page's PIC
    /// vector, but shut down where the exit shut it down, which the side doesn't say. Where hv's work for
    /// the exit ended the run, the record is the one that the exit's end leaves (`kept`).
    ///
    /// The record here has the XSAVE area and the switched MSRs that the CPU holds at the run's end. The
    /// host saves these (`Host::leave`), so it's the record that the dispatch parks
    /// (`live::lemma_live_shown`), unless no CPU would load that area, which hv then replaces
    /// (`dispatch::ran::Ran::lost`).
    pub open spec fn end(self, x: Vp) -> bool {
        match self.left() {
            None => x == self.to.rec.view(self.leaves()),
            Some(l) => {
                let y = kept(self.to).view_b(l, self.to.left);
                if self.step is Shut || self.step is Reflected {
                    x == Vp { activity: Activity::Shutdown, ..y }
                } else {
                    x == y
                }
            },
        }
    }

    /// State `t` holds the VP as the point that the run's step leads to does, in stage A with the pending
    /// events that the step leaves (`leaves`), and in stage B with the APIC side that it left, or if the run
    /// ends there, idle, as the run's end has it. An exit that hv serves itself may be a flush, during whose
    /// wait the events and the side change, so nothing is said of them.
    pub open spec fn leads(self, t: State) -> bool {
        if self.ends() {
            self.end(t.vp(self.v))
        } else {
            &&& at(t, self.cpu, self.v, self.to)
            &&& !(self.step is Served) ==> match self.left() {
                Some(l) => sided(t.vp(self.v), l, self.to.left),
                None => t.vp(self.v).events == self.leaves(),
            }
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
/// if the run ends there, the VP is idle, as the run's end leaves it (`Leg::leads`). The CPU holds
/// `after(j)` of the VP after its run to an exit that ended at point `j` (`point`).
pub open spec fn follows<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    v: VpRef,
    run: Steps<B>,
    after: spec_fn(nat) -> Record<B>,
    i: nat,
) -> bool
    decreases run.steps.len() - i,
{
    &&& at(s, cpu, v, point(run, after, i))
    &&& i < run.steps.len() ==> forall|others: Seq<SpecStep>, b: State, side: Option<LocalView>|
        #![trigger between(s, others, b, cpu), leg(run, after, i, b, cpu, v, side)]
        between(s, others, b, cpu) && leg(run, after, i, b, cpu, v, side).given() ==> {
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
        }
}

} // verus!
