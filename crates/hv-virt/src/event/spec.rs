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

/// `interrupt` if CR8, `cr8`, is below its class, its vector's bits 7:4 (hv-spec's
/// `exit::above_cr8`), and `None` otherwise. If CR8 holds back the pending interrupt with the
/// highest vector, it holds back every other one too, since none has a higher class.
pub open spec fn above_cr8(interrupt: Option<u8>, cr8: u8) -> Option<u8> {
    match interrupt {
        Some(vector) if cr8 < vector / 16 => interrupt,
        _ => None,
    }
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

/// The vector of the PIC's event among `events`, if they hold one, which stands for it alone
/// (`pic_alone`) where they hold at most one (hv-spec's `invariant::inv_pic`).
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

/// The TLFS pending interruption of type `kind`, with `vector` and instruction length `insn_len`,
/// and no error code.
pub open spec fn event_bits(kind: u64, vector: u8, insn_len: u8) -> u64 {
    1u64 | (kind << 1u64) | (((insn_len & 0xf) as u64) << 5u64) | ((vector as u64) << 16u64)
}

/// The TLFS pending interruption of type `kind`, with `vector`, error code `error_code`, and
/// instruction length `insn_len`.
pub open spec fn pending_bits(kind: u64, vector: u8, error_code: Option<u32>, insn_len: u8) -> u64 {
    match error_code {
        Some(code) => event_bits(kind, vector, insn_len) | 0x10u64 | ((code as u64) << 32u64),
        None => event_bits(kind, vector, insn_len),
    }
}

/// The TLFS pending-interruption value of delivery `redo`, which the VP's next entry makes first:
/// a software exception is privileged (type 5) for vector 1, INT1, as VMX encodes it.
pub open spec fn interruption(redo: Option<Injection>) -> u64 {
    match redo {
        None => 0,
        Some(Injection::Interrupt { vector }) => pending_bits(0, vector, None, 0),
        Some(Injection::Nmi) => pending_bits(2, 2, None, 0),
        Some(Injection::Exception { vector, error_code }) => pending_bits(3, vector, error_code, 0),
        Some(Injection::Software { vector, insn_len, exception }) => pending_bits(
            if !exception {
                4
            } else if vector == 1 {
                5
            } else {
                6
            },
            vector,
            None,
            insn_len,
        ),
    }
}

/// The event whose delivery IDT-vectoring information `info` reports cut short (VMX's format,
/// Intel SDM Vol. 3C §30.2.4), with error code `error_code` and, for a software interrupt or
/// exception, instruction length `insn_len`: none unless `info` is valid (bit 31), and none for
/// the interruption types that the information doesn't use (1 and 7, bits 10:8). An exception
/// (type 3) has its error code where bit 11 is set. hv-spec decodes the information so
/// (`exit::cut_short`, `proofs::lemma_vectored`), and a backend reports it so (hv-virt's
/// `exit::ExitInfo::reports`).
pub open spec fn vectored(info: u32, error_code: u32, insn_len: u8) -> Option<Injection> {
    let vector = (info & 0xff) as u8;
    if info & 0x8000_0000 == 0 {
        None
    } else {
        match (info >> 8u32) & 7 {
            0 => Some(Injection::Interrupt { vector }),
            2 => Some(Injection::Nmi),
            3 => Some(
                Injection::Exception {
                    vector,
                    error_code: if info & 0x800 != 0 {
                        Some(error_code)
                    } else {
                        None
                    },
                },
            ),
            4 => Some(Injection::Software { vector, insn_len, exception: false }),
            5 | 6 => Some(Injection::Software { vector, insn_len, exception: true }),
            _ => None,
        }
    }
}

/// The IDT-vectoring information and error code, in VMX's format, that report the delivery of `i`
/// cut short, which `vectored` decodes back (`proofs::lemma_encoded`): none, an external interrupt
/// (type 0), an NMI (type 2, vector 2), a hardware exception (type 3, with bit 11 for an error
/// code), or a software interrupt (type 4) or exception (type 6).
pub open spec fn encoded(i: Option<Injection>) -> (u32, u32) {
    match i {
        None => (0, 0),
        Some(Injection::Interrupt { vector }) => (0x8000_0000u32 | vector as u32, 0),
        Some(Injection::Nmi) => (0x8000_0202u32, 0),
        Some(Injection::Exception { vector, error_code }) => match error_code {
            Some(code) => (0x8000_0b00u32 | vector as u32, code),
            None => (0x8000_0300u32 | vector as u32, 0),
        },
        Some(Injection::Software { vector, exception, .. }) => (
            if exception {
                0x8000_0600u32
            } else {
                0x8000_0400u32
            } | vector as u32,
            0,
        ),
    }
}

/// The instruction length that an exit reports where it cut the delivery of `i` short and hv
/// completes no instruction (hv-virt's `exit::ExitInfo::reportable`): a software event's, as far
/// as its pending interruption holds it (`event_bits`), and 0 otherwise.
pub open spec fn cut_len(i: Option<Injection>) -> u8 {
    match i {
        Some(Injection::Software { insn_len, .. }) => insn_len & 0xf,
        _ => 0,
    }
}

/// A software event's instruction length fits the 4 bits that its pending interruption gives it
/// (`event_bits`), as an instruction's length does (at most 15 bytes). Every other event fits.
pub open spec fn len_fits(i: Option<Injection>) -> bool {
    match i {
        Some(Injection::Software { insn_len, .. }) => insn_len < 16,
        _ => true,
    }
}

} // verus!
