// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_hwspec::lapic::access::{Apic, LVT_MASK};
use hv_hwspec::lapic::local::{Pin, Signal, error_allows, lint_allows};
use hv_hwspec::lapic::mode::apic_wf;
use hv_hwspec::lapic::timer::expire_allows;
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
use crate::apic::timer::spec::due_at;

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

/// APIC side `v` of VP `vp` becomes `after` as its timer expires at `now`, as
/// hv-spec's `Step::Expire` has it (`exit::expire`, `exit::expired`): the timer is due; its expiry,
/// and the error interrupt that it may raise, leave the vLAPIC and the deadline as `after` holds
/// them; and a vector that the IRR gains pends from the VP itself (`exit::written_events`).
pub open spec fn expires(v: LocalView, vp: VpRef, now: Now, after: LocalView) -> bool {
    &&& due_at(v, now)
    &&& exists|mid: Apic| #[trigger]
        expire_allows(v.apic, v.deadline, mid, after.deadline) && error_allows(
            v.apic.ints.errors,
            mid,
            after.apic,
        )
    &&& after == LocalView {
        apic: after.apic,
        deadline: after.deadline,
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
/// (`interrupt`); and `after` is `before` with what the plan injects fresh taken (`taken`). The
/// three are tied, and `before`'s registers are well formed.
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
}

} // verus!
