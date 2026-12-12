// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_spec::exit as model;
use hv_spec::prim::{CpuId, Regs};
use hv_spec::state::{Activity, Event, State, Vp};

use super::*;

verus! {

/// The event that hv injects, if the guest can take it: the delivery that the last exit
/// interrupted, or else, unless the entry delivers a debug exception first (`debug`), a pending
/// NMI that the guest can take, or else the pending interrupt.
pub open spec fn chosen(
    interrupted: Option<Injection>,
    nmi: bool,
    interrupt: Option<u8>,
    s: Interruptibility,
    debug: bool,
) -> Option<Injection> {
    let candidate = match interrupted {
        Some(e) => Some(e),
        None => if debug {
            None
        } else if nmi && s.can_take(Injection::Nmi) {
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

/// The breakpoints that DR7 value `dr7` enables, locally or globally (L0 to L3 and G0 to G3), as
/// B0 to B3 report them.
pub open spec fn enabled_breakpoints(dr7: u64) -> u64 {
    (if dr7 & 3 != 0 {
        1u64
    } else {
        0
    }) | (if dr7 & 0xc != 0 {
        2u64
    } else {
        0
    }) | (if dr7 & 0x30 != 0 {
        4u64
    } else {
        0
    }) | (if dr7 & 0xc0 != 0 {
        8u64
    } else {
        0
    })
}

/// A guest whose pending debug exceptions are `pending` (`Reg::PendingDebug`: B0 to B3 in bits 3:0,
/// a single step in bit 4) and whose DR7 is `dr7` has a debug exception that its next entry
/// delivers before any event: a single step, or a breakpoint that DR7 enables, which is when VMX's
/// entry delivers one (SDM Vol. 3C §29.7.3, where VM entry needs the pending-debug-exceptions
/// field's enabled-breakpoint bit for B0 to B3). The ABI has no bit for RTM's debug exceptions,
/// which a VP can't enable, since its IA32_DEBUGCTL.RTM stays clear.
pub open spec fn debug_pending(pending: u64, dr7: u64) -> bool {
    pending & (0x10 | enabled_breakpoints(dr7)) != 0
}

/// hv's view of what waits for VP `vp` (a pending NMI `nmi`, the pending interrupt `interrupt`, and
/// the VP's interruptibility `state`) picks the event that hv-spec's events put first: every event
/// that waits has an x86 vector and isn't the VMM's PIC's (stage A), an NMI that hv won't inject
/// now is none that the VP can take, and the pending interrupt has the highest vector that the VP
/// can take. That's hv-abi's order: an NMI first, then the highest vector.
pub open spec fn first_pending(
    vp: Vp,
    nmi: bool,
    interrupt: Option<u8>,
    state: Interruptibility,
) -> bool {
    &&& forall|f: Event| #[trigger] vp.events.contains(f) ==> f.vector < 256
    &&& without_pic(vp.events)
    &&& !(nmi && state.can_take(Injection::Nmi)) ==> forall|f: Event| #[trigger]
        vp.events.contains(f) && f.vector == 2 ==> !model::can_take(vp.regs, vp.activity, f)
    &&& interrupt matches Some(vector) ==> forall|f: Event| #[trigger]
        vp.events.contains(f) && f.vector != 2 && model::can_take(vp.regs, vp.activity, f)
            ==> f.vector <= vector as nat
}

/// None of `events` is the VMM's PIC's (`IrqSource::Pic`): a stage A VP's events, which are the
/// VMM's, as the slot's words keep them.
pub open spec fn without_pic(events: Set<Event>) -> bool {
    forall|f: Event| #[trigger] events.contains(f) ==> !(f.source is Pic)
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
/// `exit::inject` has it: the injection takes every pending event in `e`'s slot, the others stay
/// pending (`exit::untaken`), as the slot's per-vector words keep them, in stage B the vLAPIC's
/// vector moves into its ISR (`exit::taken_regs`), and a halted VP wakes.
pub open spec fn after_inject(s: State, cpu: CpuId, e: Event) -> State {
    let v = s.running(cpu);
    s.with_vp(
        v,
        Vp {
            regs: model::taken_regs(s.partitions[v.partition].apic, s.vp(v), e),
            activity: Activity::Active,
            events: model::untaken(s.vp(v).events, e),
            ..s.vp(v)
        },
    )
}

/// The external interrupt that hv plans for stage B VP `vp`, with the PIC's vector `pic` in its
/// run page (docs/architecture/vlapic.md, "Running a stage B VP"): the PIC's while the vLAPIC
/// accepts the PIC's interrupts (`exit::accepts_pic`), ahead of the vLAPIC's highest pending
/// vector above its processor priority (hv-hwspec's `lapic::pending`).
pub open spec fn interrupt_b(vp: Vp, pic: Option<u8>) -> Option<u8> {
    if pic is Some && model::accepts_pic(vp) {
        pic
    } else {
        hv_hwspec::lapic::pending(hv_spec::abi::apic::lapic_of(vp))
    }
}

/// The PIC's events among `events` are the one that the run page's vector `pic` stands for, if
/// any, as a stage B VP keeps it: an external interrupt, not an NMI's vector.
pub open spec fn pic_alone(events: Set<Event>, pic: Option<u8>) -> bool {
    &&& forall|f: Event| #[trigger]
        events.contains(f) && f.source is Pic ==> pic == Some(f.vector as u8) && f.vector < 256
    &&& pic matches Some(p) ==> p != 2 && events.contains(
        Event { source: hv_spec::state::IrqSource::Pic, vector: p as nat },
    )
}

/// The vector of the PIC's event among `events`, if they hold one: what the run page's vector
/// stands for (`pic_alone`) in a VP that holds at most one (hv-spec's `invariant::inv_pic`).
pub open spec fn pic_vector(events: Set<Event>) -> Option<u8> {
    if exists|e: Event| #[trigger] events.contains(e) && e.source is Pic {
        Some((choose|e: Event| #[trigger] events.contains(e) && e.source is Pic).vector as u8)
    } else {
        None
    }
}

/// A snapshot of the events asserted for a VP, whether an NMI is (`nmi`) and the vectors of the
/// external interrupts that are (`vectors`), stands for hv-spec's pending events `events`: every
/// pending event has an x86 vector, an NMI is asserted exactly when one is pending (vector 2), and
/// the asserted vectors are exactly those of the other pending events. Vector 2 is an NMI's, never
/// an external interrupt's.
pub open spec fn stands_for(events: Set<Event>, nmi: bool, vectors: Set<nat>) -> bool {
    &&& forall|f: Event| #[trigger] events.contains(f) ==> f.vector < 256
    &&& nmi == exists|f: Event| #[trigger] events.contains(f) && f.vector == 2
    &&& forall|v: nat| #[trigger]
        vectors.contains(v) == (v != 2 && exists|f: Event| #[trigger]
            events.contains(f) && f.vector == v)
}

/// `interrupt` is the highest of `vectors`, or `None` if there's none.
pub open spec fn highest(vectors: Set<nat>, interrupt: Option<u8>) -> bool {
    match interrupt {
        Some(v) => vectors.contains(v as nat) && forall|w: nat| #[trigger]
            vectors.contains(w) ==> w <= v,
        None => vectors == Set::<nat>::empty(),
    }
}

/// hv's view of what a VP whose registers are `regs` and whose activity is `activity` can take,
/// `state`, agrees with hv-spec's `exit::can_take`: exactly for an NMI, and for an external
/// interrupt, hv injects it only if hv-spec lets the VP take it.
pub open spec fn agrees(state: Interruptibility, regs: Regs, activity: Activity) -> bool {
    &&& forall|f: Event|
        #![trigger model::can_take(regs, activity, f)]
        f.vector == 2 ==> model::can_take(regs, activity, f) == state.can_take(Injection::Nmi)
    &&& forall|f: Event|
        #![trigger model::can_take(regs, activity, f)]
        f.vector != 2 && f.vector < 256 && state.can_take(
            Injection::Interrupt { vector: f.vector as u8 },
        ) ==> model::can_take(regs, activity, f)
}

} // verus!
