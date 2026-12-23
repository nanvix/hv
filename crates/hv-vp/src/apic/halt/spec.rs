// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a halt decision's hold does to a stage B VP's APIC side (`super::hold`).

use vstd::prelude::*;

use hv_hwspec::lapic::mode::apic_wf;
use hv_spec::abi::apic::nmi_pending;
use hv_spec::prim::VpRef;
use hv_spec::state::{Activity, Event, IrqSource};
use hv_virt::event::Injection;

use super::{Halt, Waiting};
use crate::apic::history::LocalView;
use crate::apic::latched;
use crate::apic::plan::spec::{accepts_pic, expires, interrupt, tied_view, vlapic_regs_wf};
use crate::apic::timer::Now;
use crate::apic::timer::spec::due_at;

verus! {

/// VM entry makes a delivery that `w`'s registers hold now: the delivery to redo, once the VP can
/// take it, the exception that the VMM asked for, or, outside an interrupt shadow, the debug
/// exception that the entry delivers first (hv-spec's `exit::delivery_pending`).
pub open spec fn delivers_now(w: Waiting) -> bool {
    ||| w.redo matches Some(e) && w.state.can_take(e)
    ||| w.exception
    ||| !w.state.shadow && w.debug
}

/// What hv does with the VP of APIC side `v`, in activity `activity`, with `w` and the PIC's vector
/// `pic` in its run page (hv-spec's `exit::halt_decision`, docs/architecture/vlapic.md): a latched
/// INIT or SIPI goes first, and ends the run for the VP's next dispatch, which applies it. A halted
/// VP wakes for a delivery that VM entry makes now (`delivers_now`), or, with no delivery to redo,
/// for an NMI that it can take, or for an interrupt while it can take one: the PIC's vector while
/// the vLAPIC accepts the PIC's interrupts, or else the vLAPIC's highest vector above its processor
/// priority (`plan::spec::interrupt`). Otherwise the window's exit goes to the VMM if it asked for
/// it, no delivery waits, and the VP could take the PIC's interrupt; otherwise the VP sleeps. A VP
/// that waits for a SIPI takes nothing, so it sleeps.
pub open spec fn decision(activity: Activity, v: LocalView, w: Waiting, pic: Option<u8>) -> Halt {
    let takes = w.state.can_take(Injection::Interrupt { vector: 0 });
    let event = w.redo is None && (nmi_pending(v.events) && w.state.can_take(Injection::Nmi) || (
    interrupt(v, pic) is Some && takes));
    if latched(v.events) {
        Halt::Interrupt
    } else if !(activity is Halted) {
        Halt::Sleep
    } else if delivers_now(w) || event {
        Halt::Wake
    } else if w.window && w.redo is None && takes && accepts_pic(v) {
        Halt::Window
    } else {
        Halt::Sleep
    }
}

/// APIC side `v` once the VMM's NMI pends if `nmi`: the run page's, at a dispatch, which pends as
/// the VMM's (hv-spec's `hypercall::vp::input_events`).
pub open spec fn pended(v: LocalView, nmi: bool) -> LocalView {
    if nmi {
        LocalView { events: v.events.insert(Event { source: IrqSource::Vmm, vector: 2 }), ..v }
    } else {
        v
    }
}

/// The activity in which hv decides for APIC side `v`'s VP: halted at its HLT (`halting`), and
/// otherwise its side's.
pub open spec fn asleep(v: LocalView, halting: bool) -> Activity {
    if halting {
        Activity::Halted
    } else {
        v.activity
    }
}

/// A hold of stage B VP `vp`'s lock found APIC side `start`, decided from `before` with the VMM's
/// NMI pended if `nmi` (`pended`), and left `after`, with decision `d`, for a VP that halts at its
/// HLT if `halting`, with `w`, the PIC's vector `pic`, and the time `now`: `before` is `start`
/// (`same`), unless the timer was due at `now` and expired; `d` is none for an active VP that
/// doesn't halt, and otherwise `decision` in the activity in which hv decides (`asleep`); and
/// `after` is the side that the decision read, active if the VP wakes, and otherwise in that
/// activity. The three are tied, `before`'s registers are well formed, and `start`'s vLAPIC is as
/// hv-vlapic's always is (`plan::spec::vlapic_regs_wf`), so that hv-spec's model of the VP reads
/// it, at the timer's expiry (`switch::stage_b::expire`).
pub open spec fn holds(
    start: LocalView,
    before: LocalView,
    after: LocalView,
    same: bool,
    vp: VpRef,
    nmi: bool,
    halting: bool,
    w: Waiting,
    pic: Option<u8>,
    now: Now,
    d: Option<Halt>,
) -> bool {
    let read = pended(before, nmi);
    let activity = asleep(before, halting);
    &&& tied_view(start)
    &&& tied_view(before)
    &&& tied_view(after)
    &&& apic_wf(before.apic)
    &&& vlapic_regs_wf(start)
    &&& same == !due_at(start, now)
    &&& same ==> before == start
    &&& !same ==> expires(start, vp, now, before)
    &&& d == if activity is Active {
        None
    } else {
        Some(decision(activity, read, w, pic))
    }
    &&& after == LocalView {
        activity: if d == Some(Halt::Wake) {
            Activity::Active
        } else {
            activity
        },
        ..read
    }
}

} // verus!
