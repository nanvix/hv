// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a child's run did, as a list of steps (T7, #3034).
//!
//! A run (`super::run`) plans an entry, enters the VP, and handles its exit, over and over, until it
//! returns the CPU to the root. Each of these is a step (`Step`), and leads from one point of the
//! run to the next (`Point`): the VP's record, the PIC's vector in its run page, and whether the VP
//! is out of an entry, about to enter, or at an exit that hv hasn't handled (`Phase`). A step holds
//! the fact that hv's proofs have of it (`Step::ok`), which a lemma in `switch` shows to be hv-spec's
//! own step.
//!
//! `Steps` lists a run's steps, each from the point where the one before it ended, and `run`'s
//! contract says where the list ends (`Steps::ends`): at the record and the vector that the run
//! returns, with the stop that it returns, which its last step gives (`Step::stop`). So a run can't
//! change the VP between two steps, nor return without one, nor for another reason than its last
//! step's. `Steps::add` is the only way to add a step, and it takes the step's fact.
//!
//! Some exits have no fact yet: their step is `Step::Unstated`, which names them.

use vstd::prelude::*;

use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::exit::{Disposition, ExitInfo};
#[cfg(verus_keep_ghost)]
use hv_virt::exit::{Exit, spec::apic_access};

use super::{Exited, Late, Served, Stop};
#[cfg(verus_keep_ghost)]
use super::{fatal, forwarded, handed, pic_from, replanned, requeued, routed, shuts};
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::switch::exited::reports;

verus! {

/// Where a run is between two of its steps.
pub enum Phase {
    /// The VP is out of an entry: it's as its record and its run page's PIC vector hold it.
    Out,
    /// hv planned an entry, which injects `inject`, if anything, and carries the PIC's vector
    /// `carried` of the VP's delivery, if that delivery is the PIC's (`Pic::carried`). hv-spec's VP
    /// has the injection as its pending interruption already. The record gets it only if the entry
    /// runs nothing (`requeued`).
    Planned { inject: Option<Injection>, carried: Option<u8> },
    /// The entry ran the VP to exit `info`, which hv hasn't handled. The entry held back the
    /// delivery `held`, and carried the PIC's vector `carried`.
    Exited { info: ExitInfo, held: Option<Injection>, carried: Option<u8> },
}

/// A point of a VP's run, between two of its steps: the VP's record, the PIC's vector in its run
/// page (`Pic::left`), and the phase.
pub struct Point<B> {
    pub rec: Record<B>,
    pub left: Option<u8>,
    pub phase: Phase,
}

/// One step of a VP's run.
#[allow(clippy::large_enum_variant, reason = "only ghost code builds it")]
pub enum Step<B> {
    /// hv planned an entry, as `Late` says: hv-spec's `Inject` of the event that the plan took fresh,
    /// in stage B after the timer's `Expire`, or nothing (`switch::unplanned::lemma_late_a`,
    /// `switch::stage_b::early::lemma_late_b`).
    Planned(Late<B>),
    /// The entry ran the VP to its exit: hv-spec's `Run`.
    Ran,
    /// hv forwards the exit (`Exited::ok`), and returns the CPU to the root for this reason, which is
    /// the exit's own (`handed`): hv-spec's `exit::to_root` (`switch::exited`).
    Forwarded(Exited<B>, Stop),
    /// The exit shut the VP down (`Exited::shut`), and hv returns the CPU to the root: hv-spec's
    /// `exit::to_root` after a triple fault (`switch::shut`).
    Shut(Exited<B>),
    /// The exit is an exception that hv reflects, and that shuts the VP down (`Exited::reflected`):
    /// hv-spec's `exit::handled`, and then `exit::to_root` after a triple fault
    /// (`switch::reflected`).
    Reflected(Exited<B>),
    /// hv served the exit itself (`Served::ok`), and the VP runs on: hv-spec's `exit::handled`
    /// (`switch::served`, `switch::answered`, `switch::effected`).
    Served(Served<B>),
    /// hv returns the CPU to the root on its own, for this reason, idle only for a VP that isn't active,
    /// with the VP as it was, and with what the entry was to inject if hv planned one that ran nothing:
    /// hv-spec's `Exit::Yield` (`switch::unplanned`), if hv was interrupted. The root reads the others
    /// as an exit: an idle VP's as its halt, and an entry that the entry checks refuse
    /// (`Stop::Invalid`) as an invalid state (#3031).
    Yield(Stop),
    /// hv stops the machine, for this reason (`halts`), so the VP no longer matters.
    Halt(Stop),
    /// hv handled the exit, which `route` sent to this disposition, with no fact stated yet of what
    /// it left of the VP (`unstated`), and the run goes on, or ends for this reason.
    Unstated(Disposition, Option<Stop>),
}

impl<B: ControlBlock> Step<B> {
    /// The stop that the step ends the run with, if it does.
    pub open spec fn stop(self) -> Option<Stop> {
        match self {
            Step::Planned(_) | Step::Ran | Step::Served(_) => None,
            Step::Shut(_) | Step::Reflected(_) => Some(Stop::Shutdown),
            Step::Forwarded(_, stop) | Step::Yield(stop) | Step::Halt(stop) => Some(stop),
            Step::Unstated(_, stop) => stop,
        }
    }

    /// The step's fact, where it leads from point `from` to point `to`.
    pub open spec fn ok(self, from: Point<B>, to: Point<B>) -> bool {
        let root = Disposition::ToRoot;
        match self {
            Step::Planned(l) => planned(l, from, to),
            Step::Ran => ran(from, to),
            Step::Forwarded(e, stop) => {
                &&& e.ok() && exited(e, from, to)
                &&& forwarded(root, e.info.exit) && handed(from.rec.apic, e.info, stop)
            },
            Step::Shut(e) => e.shut() && exited(e, from, to) && shuts(root, e.info.exit),
            Step::Reflected(e) => e.reflected() && exited(e, from, to),
            Step::Served(s) => s.ok() && exited(s.exited, from, to),
            Step::Yield(stop) => {
                &&& stop is Interrupted || stop is Idle || stop is Invalid
                &&& stop is Idle ==> !(from.rec.block.guest().activity is Active)
                &&& yielded(from, to)
            },
            Step::Halt(stop) => halts(stop, from),
            Step::Unstated(d, stop) => unstated(d, stop, from, to),
        }
    }
}

/// hv planned an entry at point `from`, which it leaves at `to`, as `l` says (`Late::of`,
/// `pic_from`): from the record and, in stage B, the run page's vector of `from`, with the injection
/// and the PIC's vectors that the plan leaves. It changes neither the record nor, in stage A, the
/// run page's vector.
pub open spec fn planned<B: ControlBlock>(l: Late<B>, from: Point<B>, to: Point<B>) -> bool {
    &&& from.phase is Out
    &&& to.rec == from.rec
    &&& to.phase matches Phase::Planned { inject, carried } && {
        &&& l.of(from.rec, inject, carried is Some)
        &&& pic_from(l, from.rec, carried, to.left)
    }
    &&& if from.rec.apic {
        l.planned.rec == from.rec && l.planned.pic == from.left
    } else {
        l.planned_a.rec == from.rec && to.left == from.left
    }
}

/// The entry that hv planned at point `from` ran the VP to its exit, at point `to`: the record's
/// control block alone changed; the VP was active before and after, for hv-spec; the entry held back
/// the delivery to redo unless the plan injected one; and the PIC's vectors stayed.
pub open spec fn ran<B: ControlBlock>(from: Point<B>, to: Point<B>) -> bool {
    &&& from.phase matches Phase::Planned { inject, carried } && to.phase matches Phase::Exited {
        info,
        held,
        carried: c,
    } && {
        &&& held == if inject is None {
            from.rec.redo
        } else {
            None
        }
        &&& c == carried
    }
    &&& from.rec.block.guest().activity@ is Active && to.rec.block.guest().activity@ is Active
    &&& to.rec == Record { block: to.rec.block, ..from.rec }
    &&& to.left == from.left
}

/// Exit `e` is the one at point `from`, with the record that the entry left and the delivery that
/// it held back, and the block's report describes it for hv-spec (`reports`, `Exit::described`). hv
/// leaves the VP at `to` with the record that `e` says. The run page's vector stays, or the PIC's
/// vector that the entry carried goes back there (`Pic::handled`).
pub open spec fn exited<B: ControlBlock>(e: Exited<B>, from: Point<B>, to: Point<B>) -> bool {
    &&& from.phase matches Phase::Exited { info, held, carried } && {
        &&& e.info == info
        &&& e.held == held
        &&& to.left == from.left || from.left is None && to.left == carried
    }
    &&& e.info.wf() && reports(e.info, e.report()) && e.info.exit.described(e.report())
    &&& e.ran == from.rec
    &&& e.rec == to.rec
    &&& to.phase is Out
}

/// Exit `e` may be a stage B VP's access to its xAPIC page, which `page::page_exit` takes: a nested
/// fault of the final translation, without a reserved bit in the tables.
pub open spec fn may_be_page(e: Exit) -> bool {
    e matches Exit::NestedFault { final_translation: true, reserved: false, .. }
}

/// The exits without a fact: exit `e`, which `route` sent to `d`, a stage B VP's if `apic`, after
/// which the run goes on, or ends for `stop`. Any other exit needs one, or `finish_exit`'s proof fails.
/// So whoever adds an exit, or routes one elsewhere, states what hv's handling leaves of the VP, or
/// adds it here with the reason (#3031):
/// - A stage A VP's HLT: hv completes it before it forwards it, and `Exited::ok` has no completion.
/// - A stage B VP's HLT, and its access to its vLAPIC, by an MSR, by CR8, or in its xAPIC page
///   (`page::page_exit`): `halting`, `decided`, and `accessed` state what hv does at its holds of the
///   VP's lock, but nothing states what's left of the VP where the handling ends.
/// - An exit after which the VP just runs on: one of hv's own windows, an INIT, or a nested fault that
///   the partition's tables no longer cause. `Exited::ok` fits, but the run doesn't state it there.
pub open spec fn factless(apic: bool, d: Disposition, e: Exit, stop: Option<Stop>) -> bool {
    match d {
        Disposition::ToRoot => e is Hlt && stop is Some || e is NestedFault && (stop is None || apic
            && may_be_page(e) && (stop matches Some(Stop::Interrupted | Stop::ApicEoi { .. }))),
        Disposition::Handle => apic && (e is Hlt || apic_access(e) is Some),
        Disposition::Deliver | Disposition::Drop => stop is None,
        _ => false,
    }
}

/// hv handled the exit at point `from`, which `route` sent to `d` (`routed`), and of which no fact is
/// stated (`factless`), and leaves the VP at `to`. Only the PIC's vectors are told, and that the run
/// ends for the exit's own reason where `route` returns it to the root (`handed`), but for a stage B
/// VP's EOI, which its VMM's IOAPIC takes.
pub open spec fn unstated<B: ControlBlock>(
    d: Disposition,
    stop: Option<Stop>,
    from: Point<B>,
    to: Point<B>,
) -> bool {
    &&& from.phase matches Phase::Exited { info, carried, .. } && {
        &&& routed(from.rec.apic, d, info.exit)
        &&& factless(from.rec.apic, d, info.exit, stop)
        &&& d is ToRoot ==> (stop matches Some(s) ==> may_be_page(info.exit) && s is ApicEoi
            || handed(from.rec.apic, info, s))
        &&& to.left == from.left || from.left is None && to.left == carried
    }
    &&& to.phase is Out
}

/// hv stops the machine for `stop` at point `from`: at an exit that's `fatal`, or where a machine check
/// failed the entry that it planned, or had the backend give up its exit (`Processor::given_up`).
pub open spec fn halts<B: ControlBlock>(stop: Stop, from: Point<B>) -> bool {
    match from.phase {
        Phase::Out => false,
        Phase::Planned { .. } => stop is MachineCheck,
        Phase::Exited { info, .. } => fatal(info.exit, stop),
    }
}

/// hv returns the CPU to the root at point `from`, out of an entry or before one that it planned ran
/// anything, and leaves the VP at `to`: with the entry's injection as its delivery to redo
/// (`requeued`), and with a control block that took at most the entry's plan and TSC offset
/// (`replanned`).
pub open spec fn yielded<B: ControlBlock>(from: Point<B>, to: Point<B>) -> bool {
    let rec = match from.phase {
        Phase::Planned { inject, carried } => requeued(from.rec, inject, carried is Some),
        _ => from.rec,
    };
    &&& !(from.phase is Exited)
    &&& to.rec == Record { block: to.rec.block, ..rec }
    &&& to.rec.block == rec.block || replanned(rec.block.guest(), to.rec.block.guest())
    &&& to.left == from.left
    &&& to.phase is Out
}

/// The steps of a VP's run, from the point where it started (`start`): each step with the point that
/// it leads to.
pub struct Steps<B> {
    pub start: Point<B>,
    pub steps: Seq<(Step<B>, Point<B>)>,
}

impl<B: ControlBlock> Steps<B> {
    /// The point that step `i` starts from: where the one before it ended, or the run's start.
    pub closed spec fn at(self, i: int) -> Point<B> {
        if i == 0 {
            self.start
        } else {
            self.steps[i - 1].1
        }
    }

    /// The point that the run started from.
    pub closed spec fn first(self) -> Point<B> {
        self.start
    }

    /// Each step's fact holds from the point where the one before it ended, and no step but the last
    /// one ends the run.
    spec fn ok(self) -> bool {
        forall|i: int|
            0 <= i < self.steps.len() ==> {
                &&& (#[trigger] self.steps[i]).0.ok(self.at(i), self.steps[i].1)
                &&& i + 1 < self.steps.len() ==> self.steps[i].0.stop() is None
            }
    }

    /// The run's steps are right (`Steps::ok`), and lead to the point with record `rec`, the run
    /// page's PIC vector `left`, and phase `phase`. `stop` is the last step's, or none if the run goes
    /// on. It's closed, and takes the point's parts, so that the run, which only hands it on, neither
    /// unfolds it nor compares records.
    pub closed spec fn ends(
        self,
        rec: Record<B>,
        left: Option<u8>,
        phase: Phase,
        stop: Option<Stop>,
    ) -> bool {
        &&& self.ok()
        &&& self.at(self.steps.len() as int) == Point { rec, left, phase }
        &&& stop == if self.steps.len() == 0 {
            None
        } else {
            self.steps.last().0.stop()
        }
    }

    /// A run that starts with record `rec` and the run page's PIC vector `left`, before its first
    /// step.
    pub proof fn begin(rec: Record<B>, left: Option<u8>) -> (r: Self)
        ensures
            r.ends(rec, left, Phase::Out, None),
            r.first() == (Point { rec, left, phase: Phase::Out }),
    {
        Steps { start: Point { rec, left, phase: Phase::Out }, steps: Seq::empty() }
    }

    /// Adds `step`, which leads from the point where the run is, with record `rec`, vector `left`, and
    /// phase `phase`, to point `to`, as the step's fact says (`Step::ok`).
    pub proof fn add(
        self,
        rec: Record<B>,
        left: Option<u8>,
        phase: Phase,
        step: Step<B>,
        to: Point<B>,
    ) -> (r: Self)
        requires
            self.ends(rec, left, phase, None),
            step.ok(Point { rec, left, phase }, to),
        ensures
            r.first() == self.first(),
            r.ends(to.rec, to.left, to.phase, step.stop()),
    {
        hide(Step::ok);
        let r = Steps { start: self.start, steps: self.steps.push((step, to)) };
        assert forall|i: int| 0 <= i < r.steps.len() implies {
            &&& (#[trigger] r.steps[i]).0.ok(r.at(i), r.steps[i].1)
            &&& i + 1 < r.steps.len() ==> r.steps[i].0.stop() is None
        } by {
            assert(r.at(i) == self.at(i));
            if i < self.steps.len() {
                assert(self.steps[i] == r.steps[i]);
            }
        }
        r
    }
}

} // verus!
