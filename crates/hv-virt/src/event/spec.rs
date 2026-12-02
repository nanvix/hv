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
