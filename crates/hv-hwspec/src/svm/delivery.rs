// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How events reach a guest under SVM (APM Vol. 2 §15.17, §15.20, §15.21; §15.7.2, §15.7.3): the
//! global interrupt flag (GIF), which holds events back while hv switches state; what VMRUN does
//! with the event that it injects, in `svm::event`'s format, and what EXITINTINFO then reports;
//! the return address of an injected software interrupt; the interrupt shadow; virtual interrupts;
//! and NMIs without NMI virtualization.
//!
//! VMRUN sets GIF once it has loaded the guest's state (§15.5.1), #VMEXIT clears it (§15.6), and
//! STGI and CLGI set and clear it (§15.17). VMRUN delivers the event that EVENTINJ holds, if its V
//! bit is set, before the guest's first instruction, without checking intercepts, though the
//! exceptions that its delivery raises check theirs; like any delivery, it's recorded in
//! EXITINTINFO, so an exit that interrupts it reports it there (§15.20, §15.7.3). An injected NMI
//! doesn't block further NMIs (§15.20), and without NMI virtualization the VMCB holds no NMI
//! blocking (V_NMI_MASK is NMI virtualization's, §15.21.10), so the hypervisor tracks a guest's NMI
//! blocking itself: it's set by an NMI's delivery, and an IRET clears it only once it completes or,
//! if it switches tasks, once it has updated the outgoing TSS; an IRET that faults before then
//! leaves it set (§8.1.4).
//! The model covers VMCBs that `svm::vmrun::vmcb_modeled` allows, so without virtual GIF, NMI
//! virtualization, or the AVIC.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::svm::event::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// An event that GIF governs (Table 15-10).
pub enum GifEvent {
    Init,
    Nmi,
    /// An SMI that a device or another processor asserts.
    ExternalSmi,
    /// An SMI from I/O trapping.
    InternalSmi,
    /// A physical maskable interrupt.
    Intr,
    /// A virtual interrupt (§15.21.4).
    VirtualIntr,
    /// A debug exception or trap from a breakpoint-register match.
    Breakpoint,
    MachineCheck,
}

/// What the processor does with an event while GIF is 0 (Table 15-10).
pub enum WhileGifClear {
    /// The event waits until GIF is 1.
    HeldPending,
    /// The event is lost.
    Discarded,
    /// The event waits if the processor can hold it, which is implementation-dependent, and
    /// otherwise shuts the processor down.
    HeldOrShutdown,
}

/// What the processor does with event `e` while GIF is 0 (Table 15-10). While GIF is 1, it handles
/// every event as it would without SVM, and in both, a debug trap from RFLAGS.TF.
pub open spec fn while_gif_clear(e: GifEvent) -> WhileGifClear {
    match e {
        GifEvent::InternalSmi | GifEvent::Breakpoint => WhileGifClear::Discarded,
        GifEvent::MachineCheck => WhileGifClear::HeldOrShutdown,
        _ => WhileGifClear::HeldPending,
    }
}

/// Whether EXITINTINFO `info` reports a delivery that the exit interrupted: V, bit 31. *Reading:*
/// the model takes the other bits as undefined while V is clear. §15.7.2 says so only of the error
/// code without EV, but §15.7.3 clears V alone once a delivery succeeds, so the other bits may hold
/// a stale event, as the probe saw. In EXITINTINFO, the events of INT1 (ICEBP), INT3, and
/// INTO are exceptions (TYPE 3), and only INTn's are software interrupts (TYPE 4); with several
/// exceptions, it reports their combination but for the last one, which the exit reports
/// (§15.7.2).
pub open spec fn delivery_interrupted(info: u64) -> bool {
    event_valid(info)
}

/// Whether EXITINTINFO `info` reports the delivery of EVENTINJ `inj`: the same type, vector but
/// for an NMI, which ignores it, and error-code flag, and with that flag the same error code.
pub open spec fn reports(info: u64, inj: u64) -> bool {
    &&& event_valid(info) && event_type(info) == event_type(inj)
    &&& event_type(inj) != EVENT_NMI ==> event_vector(info) == event_vector(inj)
    &&& event_ev(info) == event_ev(inj)
    &&& event_ev(inj) ==> event_error_code(info) == event_error_code(inj)
}

/// What EXITINTINFO `info` may be at the first #VMEXIT after a VMRUN that entered the guest with
/// EVENTINJ `inj` (§15.20, §15.7.2, §15.7.3): with nothing injected, or once the guest took the
/// injected event, it reports whatever delivery the exit interrupted, if any; until then, it
/// reports the injected event, since VMRUN delivers it before the guest's first instruction and
/// records it as any delivery. The guest took the event (`taken`) once its delivery completed, or
/// once a secondary exception that its delivery raised, without an intercept, combined with it
/// into a later event, such as #DF, and the processor began to deliver that event, which
/// EXITINTINFO then records instead (§15.7.3). An intercept of the combined event itself, such as
/// #DF's, exits before that, with EXITINTINFO still reporting the injected event. So the guest
/// took the injected event if EXITINTINFO's V is clear, and a hypervisor that injects again
/// whatever EXITINTINFO reports loses no event.
pub open spec fn first_exit_info_ok(inj: u64, info: u64, taken: bool) -> bool {
    event_valid(inj) && !taken ==> reports(info, inj)
}

/// Whether `ret` is a return address that the injection of event `inj` may push for a guest whose
/// VMCB holds RIP `rip` and next RIP `next_rip`, on a processor with the next-RIP save if
/// `nrips` (§15.20): RIP, and with the next-RIP save also next RIP, for a software interrupt
/// (TYPE 4) or exception 3 or 4, which the injection treats as raised by INTn, INT3, or INTO. The
/// APM says that a processor without the next-RIP save can't inject software interrupts properly,
/// and the model reads it as pushing RIP; hv advances RIP past the instruction, and with the
/// next-RIP save writes next RIP too. Other events push RIP, as for any fault or interrupt.
pub open spec fn injected_return_ok(
    inj: u64,
    rip: u64,
    next_rip: u64,
    nrips: bool,
    ret: u64,
) -> bool {
    let soft = event_type(inj) == EVENT_SOFTWARE_INT || (event_type(inj) == EVENT_EXCEPTION && (
    event_vector(inj) == 3 || event_vector(inj) == 4));
    ret == rip || (soft && nrips && ret == next_rip)
}

/// Whether interrupt-state word `state` (Table B-1, 068h) puts the guest in an interrupt shadow:
/// INTERRUPT_SHADOW, bit 0, set after STI sets RFLAGS.IF and after MOV SS and POP SS. VMRUN loads
/// it and #VMEXIT saves it (§15.21.5). While it's set, the guest doesn't recognize maskable
/// interrupts, physical or virtual, nor certain debug traps, and NMIs may wait too (§15.13.2).
pub open spec fn interrupt_shadow(state: u64) -> bool {
    bit(state, 0)
}

/// Whether the guest can take the virtual interrupt that virtual-interrupt word `vi` (Table B-1,
/// 060h) requests, for RFLAGS `rflags`, interrupt-state word `state`, and GIF `gif` (§15.21.4):
/// V_IRQ (bit 8) is set; V_IGN_TPR (bit 20) is set, or V_INTR_PRIO (bits 19:16) is above V_TPR
/// (bits 3:0); RFLAGS.IF (bit 9) is set, which governs virtual interrupts with or without
/// V_INTR_MASKING (§15.21.1); no interrupt shadow holds; and GIF is set, without which the virtual
/// interrupt waits (Table 15-10). VMRUN sets GIF, but a guest may clear it with CLGI unless its
/// VMCB intercepts CLGI; with virtual GIF, which the model keeps off, VGIF governs instead.
/// Eligibility isn't delivery: physical interrupts come first, and with the VINTR intercept the
/// guest exits with `exit::VMEXIT_VINTR` instead, its virtual interrupt still pending in V_IRQ
/// (§15.13.5, §15.21.6). Otherwise the guest takes it, which clears V_IRQ, and #VMEXIT saves that.
pub open spec fn virtual_interrupt_eligible(vi: u64, rflags: u64, state: u64, gif: bool) -> bool {
    &&& gif
    &&& bit(vi, 8)
    &&& bit(vi, 20) || bits(vi, 19, 16) > bits(vi, 3, 0)
    &&& bit(rflags, 9)
    &&& !interrupt_shadow(state)
}

} // verus!
