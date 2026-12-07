// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;
use hv_hwspec::lapic::local::{Pin, Signal, lint_allows};
use hv_hwspec::lapic::{dispatch, pending};
use hv_hwspec::msr::apic_mode;
use hv_spec::abi::apic::{irr, nmi_pending};
use hv_spec::exit::untaken;
use hv_spec::state::{Event, IrqSource};
use hv_virt::event::spec::chosen;
use hv_virt::event::{Injection, Interruptibility, Plan};

use crate::apic::history::LocalView;

verus! {

/// The vLAPIC of APIC side `v` holds the IRR that its pending events give, and none of them is the
/// VMM's PIC's, as a tied side's (`apic::tied`).
pub open spec fn tied_view(v: LocalView) -> bool {
    &&& irr(v.events) == v.apic.ints.irr
    &&& forall|e: Event| #[trigger] v.events.contains(e) ==> !(e.source is Pic)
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

/// A hold of a stage B VP's lock planned the VP's next entry from APIC side `before` and left
/// `after`, with the plan `p` and whether it injects the PIC's vector fresh (`from`), for
/// delivery to redo `redo`, blocking `state`, a debug exception first if `debug`, and the PIC's
/// vector `pic`: the plan's injection is hv-virt's choice from the delivery to redo, the NMI, and
/// the interrupt that `before` gives (`interrupt`), and `after` is `before` with what the plan
/// injects fresh taken (`taken`). Both are tied.
pub open spec fn plans(
    before: LocalView,
    after: LocalView,
    redo: Option<Injection>,
    state: Interruptibility,
    debug: bool,
    pic: Option<u8>,
    p: Plan,
    from: bool,
) -> bool {
    &&& tied_view(before)
    &&& tied_view(after)
    &&& p.inject == chosen(redo, nmi_pending(before.events), interrupt(before, pic), state, debug)
    &&& p.inject matches Some(i) ==> state.can_take(i)
    &&& after == taken(before, fresh(redo, p.inject), pic)
    &&& from == from_pic(before, fresh(redo, p.inject), pic)
}

} // verus!
