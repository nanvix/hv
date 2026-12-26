// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_hwspec::lapic::access::{Apic, LVT_MASK};
use hv_hwspec::lapic::local::{Pin, Signal, error_allows, lint_allows};
use hv_hwspec::lapic::mode::apic_wf;
use hv_hwspec::lapic::{dispatch, pending};
use hv_hwspec::msr::apic_mode;
use hv_spec::abi::apic::{VERSION, irr, nmi_pending};
use hv_spec::exit::{is_init, is_sipi, untaken, written_events};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, IrqSource};
use hv_virt::event::spec::chosen;
use hv_virt::event::{Injection, Interruptibility, Plan};

use crate::apic::history::LocalView;
use crate::apic::latched;
use crate::apic::timer::Now;
use crate::apic::timer::spec::{due_at, ends};

verus! {

/// The vLAPIC of APIC side `v` holds the IRR that its pending events give, and none of them is the
/// VMM's PIC's, and each has a vector below 256 or is a latched INIT or SIPI, as a tied side's
/// (`apic::tied`).
pub open spec fn tied_view(v: LocalView) -> bool {
    &&& irr(v.events) == v.apic.ints.irr
    &&& forall|e: Event| #[trigger]
        v.events.contains(e) ==> !(e.source is Pic) && (e.vector < 256 || is_init(e) || is_sipi(e))
}

/// The registers of APIC side `v`'s vLAPIC are as hv-vlapic's always are, as
/// `apic::state::model::vlapic_wf` says, so that hv-spec's model of the side's VP reads them
/// (`switch::stage_b::side::lemma_apic_of_b`). The plan's contract (`super::plan_take`,
/// `child::PlannedB::ok`) states it with this copy of `vlapic_wf`'s body, not with `vlapic_wf`:
/// naming `vlapic_wf` there would move its declaration in the SMT queries of the VP port's modules
/// (`vps`), which are seed-sensitive (#2487). `switch::stage_b::side::lemma_vlapic_regs_wf` checks
/// that the copy still says what `vlapic_wf` says.
pub open spec fn vlapic_regs_wf(v: LocalView) -> bool {
    &&& apic_wf(v.apic)
    &&& v.apic.version == VERSION
    &&& v.apic.xapic_id == v.apic.x2apic_id as u8
    &&& v.apic.lvt[0] == LVT_MASK
}

/// The vLAPIC of APIC side `v` accepts the PIC's interrupts, as hv-vlapic's `accepts_pic` and
/// hv-spec's `exit::accepts_pic` decide it.
pub open spec fn accepts_pic(v: LocalView) -> bool {
    lint_allows(v.apic, apic_mode(v.base), Pin::Lint0, v.apic, Some(Signal::ExtInt))
}

/// The external interrupt that hv plans for APIC side `v`'s VP, with the PIC's vector `pic` in
/// the VP's run page: the PIC's while the vLAPIC accepts the PIC's interrupts, ahead of the
/// vLAPIC's highest pending vector above its processor priority (docs/architecture/vlapic.md,
/// "Running a stage B VP").
pub open spec fn interrupt(v: LocalView, pic: Option<u8>) -> Option<u8> {
    if pic is Some && accepts_pic(v) {
        pic
    } else {
        pending(v.apic.ints)
    }
}

/// What a plan with delivery to redo `redo` injects fresh, if it injects `inject`: nothing while a
/// delivery waits, whose injection is a redelivery.
pub open spec fn fresh(redo: Option<Injection>, inject: Option<Injection>) -> Option<Injection> {
    if redo is Some {
        None
    } else {
        inject
    }
}

/// `fresh`, injected into APIC side `v`'s VP, is the PIC's vector `pic`, which the run page keeps.
pub open spec fn from_pic(v: LocalView, fresh: Option<Injection>, pic: Option<u8>) -> bool {
    &&& fresh matches Some(Injection::Interrupt { vector }) && pic == Some(vector)
    &&& accepts_pic(v)
}

/// APIC side `v` once hv takes `fresh`, which it injects fresh with the PIC's vector `pic` in the
/// run page, as hv-spec's `inject` takes an event (`exit::untaken`, `exit::taken_regs`): an NMI
/// takes the NMI's events, and the vLAPIC's vector moves from its IRR to its ISR and takes that
/// vector's events. The PIC's vector, which the run page keeps, and no fresh injection leave `v`
/// as it is.
pub open spec fn taken(v: LocalView, fresh: Option<Injection>, pic: Option<u8>) -> LocalView {
    match fresh {
        Some(Injection::Nmi) => LocalView {
            events: untaken(v.events, Event { source: IrqSource::Vmm, vector: 2 }),
            ..v
        },
        Some(Injection::Interrupt { vector }) => if from_pic(v, fresh, pic) {
            v
        } else {
            LocalView {
                apic: Apic { ints: dispatch(v.apic.ints, vector), ..v.apic },
                events: untaken(v.events, Event { source: IrqSource::Vmm, vector: vector as nat }),
                ..v
            }
        },
        _ => v,
    }
}

/// APIC side `v` of VP `vp` becomes `after` as its timer expires at `now`, as hv-spec's
/// `Step::Expire` has it (`exit::expire`, `exit::expired`): the timer is due; its expiry, in the
/// mode that it's in (`timer::spec::ends`), and the error interrupt that it may raise, leave the
/// vLAPIC, the deadline and the count as `after` holds them; and a vector that the IRR gains pends
/// from the VP itself (`exit::written_events`).
pub open spec fn expires(v: LocalView, vp: VpRef, now: Now, after: LocalView) -> bool {
    &&& exists|mid: Apic| #[trigger]
        ends(v, now, mid, after) && error_allows(v.apic.ints.errors, mid, after.apic)
    &&& after == LocalView {
        apic: after.apic,
        deadline: after.deadline,
        count: after.count,
        held: after.held,
        events: written_events(v.events, after.apic, vp),
        ..v
    }
}

/// A hold of stage B VP `vp`'s lock found APIC side `start`, an active VP's with no latched INIT or
/// SIPI, planned the VP's next entry from `before`, and left `after`, with the plan `p` and whether
/// it injects the PIC's vector fresh (`from`), for delivery to redo `redo`, blocking `state`, a
/// debug exception first if `debug`, the PIC's vector `pic`, and the time `now`, if any: `before`
/// is `start` (`same`), unless the timer was due at `now` and expired; the plan's injection
/// is hv-virt's choice from the delivery to redo, the NMI and the interrupt that `before` gives
/// (`interrupt`), and its windows are those that `windowed` says; and `after` is `before` with what
/// the plan injects fresh taken (`taken`). The three are tied, and `before`'s registers are well
/// formed.
pub open spec fn plans(
    start: LocalView,
    before: LocalView,
    after: LocalView,
    same: bool,
    vp: VpRef,
    redo: Option<Injection>,
    state: Interruptibility,
    debug: bool,
    pic: Option<u8>,
    now: Option<Now>,
    p: Plan,
    from: bool,
) -> bool {
    let due_now = (now matches Some(now) && due_at(start, now));
    &&& start.activity is Active
    &&& !latched(start.events)
    &&& tied_view(start)
    &&& tied_view(before)
    &&& tied_view(after)
    &&& apic_wf(before.apic)
    &&& same == !due_now
    &&& same ==> before == start
    &&& !same ==> (now matches Some(now) && expires(start, vp, now, before))
    &&& p.inject == chosen(redo, nmi_pending(before.events), interrupt(before, pic), state, debug)
    &&& p.inject matches Some(i) ==> state.can_take(i)
    &&& after == taken(before, fresh(redo, p.inject), pic)
    &&& from == from_pic(before, fresh(redo, p.inject), pic)
    &&& windowed(before, redo, pic, p, from)
}

/// The windows of plan `p`, which hv makes from APIC side `before` for delivery to redo `redo` and
/// the PIC's vector `pic`, injecting the PIC's vector fresh if `from`: hv-virt's `plan`'s, the window
/// of the delivery to redo while the plan holds it back, and otherwise those of the NMI and the
/// interrupt (`interrupt`) that the plan leaves waiting; but the PIC's vector, injected fresh, leaves
/// the interrupt window open for the vLAPIC's pending vector, if any.
pub open spec fn windowed(
    before: LocalView,
    redo: Option<Injection>,
    pic: Option<u8>,
    p: Plan,
    from: bool,
) -> bool {
    if redo is Some && p.inject is None {
        &&& p.interrupt_window == (redo matches Some(Injection::Interrupt { .. }))
        &&& p.nmi_window == (redo == Some(Injection::Nmi))
    } else {
        &&& p.interrupt_window == if from {
            pending(before.apic.ints) is Some
        } else {
            interrupt(before, pic) is Some && !(redo is None && p.inject matches Some(
                Injection::Interrupt { .. },
            ))
        }
        &&& p.nmi_window == (nmi_pending(before.events) && !(redo is None && p.inject == Some(
            Injection::Nmi,
        )))
    }
}

} // verus!
