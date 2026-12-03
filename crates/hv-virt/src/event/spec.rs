// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_spec::exit as model;
use hv_spec::prim::CpuId;
use hv_spec::state::{Event, State, Vp};

use super::*;

verus! {

/// The event that hv injects, if the guest can take it: the delivery that the last exit
/// interrupted, or else a pending NMI that the guest can take, or else the pending interrupt.
pub open spec fn chosen(
    interrupted: Option<Injection>,
    nmi: bool,
    interrupt: Option<u8>,
    s: Interruptibility,
) -> Option<Injection> {
    let candidate = match interrupted {
        Some(e) => Some(e),
        None => if nmi && s.can_take(Injection::Nmi) {
            Some(Injection::Nmi)
        } else if let Some(vector) = interrupt {
            Some(Injection::Interrupt { vector })
        } else {
            None
        },
    };
    if candidate matches Some(e) && s.can_take(e) {
        candidate
    } else {
        None
    }
}

/// hv's view of what waits for VP `vp` (a pending NMI `nmi`, the pending interrupt `interrupt`, and
/// the VP's interruptibility `state`) picks the event that hv-spec's events put first: every event
/// that waits has an x86 vector, an NMI that hv won't inject now is none that the VP can take, and
/// the pending interrupt has the highest vector that the VP can take. That's hv-abi's order: an
/// NMI first, then the highest vector.
pub open spec fn first_pending(
    vp: Vp,
    nmi: bool,
    interrupt: Option<u8>,
    state: Interruptibility,
) -> bool {
    &&& forall|f: Event| #[trigger] vp.events.contains(f) ==> f.vector < 256
    &&& !(nmi && state.can_take(Injection::Nmi)) ==> forall|f: Event| #[trigger]
        vp.events.contains(f) && f.vector == 2 ==> !model::can_take(vp.regs, vp.activity, f)
    &&& interrupt matches Some(vector) ==> forall|f: Event| #[trigger]
        vp.events.contains(f) && f.vector != 2 && model::can_take(vp.regs, vp.activity, f)
            ==> f.vector <= vector as nat
}

/// Injection `i` delivers hv-spec event `e`: an interrupt with its vector, or an NMI (vector 2).
/// An exception that hv raises is part of the exit step that raises it, and a redelivery
/// completes the injection that an exit interrupted, so neither is a step of its own.
pub open spec fn delivers(i: Injection, e: Event) -> bool {
    match i {
        Injection::Interrupt { vector } => e.vector == vector as nat,
        Injection::Nmi => e.vector == 2,
        _ => false,
    }
}

/// The state after hv injects pending event `e` into the VP that `cpu` runs, as hv-spec's
/// `exit::inject` has it.
pub open spec fn after_inject(s: State, cpu: CpuId, e: Event) -> State {
    let v = s.running(cpu);
    s.with_vp(
        v,
        Vp { regs: model::injected(s.vp(v).regs, e), events: s.vp(v).events.remove(e), ..s.vp(v) },
    )
}

} // verus!
