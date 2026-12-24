// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::abi::apic::{apic_of, base, count, deadline, vlapic_events, written_regs};
use hv_spec::env::{fixed_receipt, received};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, IrqSource, Receipt, Vp};
use vstd::prelude::*;

use crate::apic::history::LocalView;
use crate::apic::regs::spec::side_regs;
use crate::apic::send::spec::takes_fixed;

verus! {

/// A parked-shut VP still receives through its APIC side, which does not encode `Shutdown`.
pub open spec fn agrees(x: Vp, b: LocalView) -> bool {
    &&& apic_of(x) == b.apic && base(x.regs) == b.base && deadline(x.regs) == b.deadline
    &&& count(x.regs) == b.count
    &&& vlapic_events(x.events) == b.events
}

/// Overlay only what the addressed hold observes. The rest of the VP, including a shutdown and
/// any PIC events from its run page, is not owned by the APIC lock.
pub open spec fn at(v: Vp, side: LocalView) -> Vp {
    Vp {
        regs: side_regs(v.regs, side),
        events: side.events.union(v.events.filter(|e: Event| e.source is Pic)),
        ..v
    }
}

/// The actual before/after entries construct both endpoints of one addressed model step.
pub open spec fn applied(
    v: Vp,
    vp: VpRef,
    vector: u8,
    b: LocalView,
    a: LocalView,
    t: Receipt,
) -> bool {
    let x = at(v, b);
    let e = Event { source: IrqSource::Vmm, vector: vector as nat };
    &&& agrees(x, b)
    &&& if vector == 2 {
        t is Pend
    } else {
        fixed_receipt(x, vector, false, t)
    }
    &&& received(x, vp, e, t) == at(v, a)
}

pub open spec fn step(x: Vp, vp: VpRef, vector: u8, a: LocalView, t: Receipt) -> bool {
    let e = Event { source: IrqSource::Vmm, vector: vector as nat };
    &&& fixed_receipt(x, vector, false, t)
    &&& received(x, vp, e, t) == if t is Dropped {
        x
    } else {
        Vp {
            regs: written_regs(x.regs, a.apic, a.base, a.deadline, a.count),
            events: a.events.union(x.events.filter(|f: Event| f.source is Pic)),
            ..x
        }
    }
}

/// Acceptance depends on the side as found, not on whether its IRR changed. For a VP
/// represented by that hold, the single model step keeps its separate run-page PIC events.
pub open spec fn modeled(vp: VpRef, vector: u8, b: LocalView, a: LocalView, t: Receipt) -> bool {
    &&& t == if takes_fixed(b) {
        Receipt::Fixed { apic: a.apic }
    } else {
        Receipt::Dropped
    }
    &&& forall|x: Vp| #[trigger] agrees(x, b) ==> step(x, vp, vector, a, t)
}

/// An addressed NMI only adds the VMM event. Its receiver keeps its own activity, even if it
/// is parked shut, and its run-page PIC events never become APIC events.
pub open spec fn nmi(vp: VpRef, b: LocalView, a: LocalView) -> bool {
    let e = Event { source: IrqSource::Vmm, vector: 2 };
    &&& a == LocalView { events: b.events.insert(e), ..b }
    &&& forall|x: Vp|
        vlapic_events(x.events) == b.events ==> #[trigger] received(x, vp, e, Receipt::Pend) == Vp {
            events: a.events.union(x.events.filter(|f: Event| f.source is Pic)),
            ..x
        }
}

} // verus!
