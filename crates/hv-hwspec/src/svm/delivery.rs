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
//! EXITINTINFO, so an exit that interrupts it reports it there (§15.20, §15.7.3). Under the
//! intercepts that make the guest's own events of a kind exit before their delivery, a delivery of
//! that kind that EXITINTINFO then reports is the injected one, and until the guest takes that, it
//! runs no instruction, so in long mode the exit saves the RIP that VMRUN loaded. An injected NMI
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
#[cfg(verus_only)]
use crate::svm::exit::*;
#[cfg(verus_only)]
use crate::svm::vmcb::*;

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

/// Whether controls `c` make every event of the kind that EXITINTINFO `info` reports exit before
/// its delivery starts in the guest, so that no delivery of that kind starts there but EVENTINJ's,
/// which skips intercept checks (§15.20):
/// - an external or virtual interrupt (TYPE 0), with the INTR intercept, which exits on a physical
///   maskable interrupt and leaves it pending (§15.7, §15.13), and either the VINTR intercept,
///   which exits just before the guest would take a virtual interrupt (§15.21.6), or V_IRQ
///   (`Control::virtual_interrupt` bit 8) clear, which without the AVIC only VMRUN loads
///   (§15.21.4);
/// - an NMI (TYPE 2), with the NMI intercept, which exits and holds the NMI pending (§15.21.9);
/// - exception `v` (TYPE 3), INT3's and INTO's included, with its exception intercept, which is
///   checked before the exception is combined with an earlier one and before its delivery, an
///   exception that combining them gives checking its own (§15.7, §15.7.3, §15.12), and for #DB
///   (vector 1) with the ICEBP intercept too, since ICEBP's #DB, which EXITINTINFO reports as
///   exception 1, skips the #DB intercept and exits only through ICEBP's, before ICEBP raises it
///   (`svm::intercepts::exception_exits`);
/// - a software interrupt (TYPE 4), which only INTn raises (§15.7.2), with the INTn intercept,
///   which triggers before INTn checks any exception (Table 15-7).
pub open spec fn delivery_exits(c: Control, info: u64) -> bool {
    let (t, v) = (event_type(info), event_vector(info));
    ||| t == EVENT_INTR && intercepted(c, VMEXIT_INTR) && (intercepted(c, VMEXIT_VINTR) || !bit(
        c.virtual_interrupt,
        8,
    ))
    ||| t == EVENT_NMI && intercepted(c, VMEXIT_NMI)
    ||| t == EVENT_EXCEPTION && v < 32 && intercepted(c, (VMEXIT_EXCP0 + v) as u64) && (v != 1
        || intercepted(c, VMEXIT_ICEBP))
    ||| t == EVENT_SOFTWARE_INT && intercepted(c, VMEXIT_SWINT)
}

/// What else EXITINTINFO `info` may be at the first #VMEXIT after a VMRUN with controls `c` that
/// entered the guest with EVENTINJ `inj`, where `taken` is whether the guest took it: if it reports
/// a delivery of a kind that `delivery_exits` makes exit, that delivery is EVENTINJ's, which the
/// guest hasn't taken. The model reads the sources of each kind that the APM names as all of them:
/// EVENTINJ, and physical maskable interrupts and V_IRQ for TYPE 0, physical NMIs for TYPE 2, the
/// guest's exceptions for TYPE 3, and INTn for TYPE 4, since `vmcb_modeled` keeps NMI
/// virtualization and the AVIC off.
pub open spec fn first_exit_source_ok(c: Control, inj: u64, info: u64, taken: bool) -> bool {
    delivery_interrupted(info) && delivery_exits(c, info) ==> event_valid(inj) && !taken
}

/// Whether `rip` may be the RIP that the first #VMEXIT, with exit code `code`, saves after a VMRUN
/// that loaded RIP `rip0` and EFER `efer` and entered the guest with EVENTINJ `inj`, where `taken`
/// is whether the guest took it (§15.7.1, §15.20): until the guest takes the injected event, it
/// runs no instruction, so in long mode (EFER.LMA, bit 10), where no delivery goes through a task
/// gate (§8.9.1), the saved RIP is `rip0`, wherever the exit saves a defined RIP
/// (`svm::exit::rip_defined`): an intercepted #DF, which can leave the injected event untaken,
/// saves an undefined one (§15.12.9). Elsewhere a delivery through a task gate loads the new task's
/// RIP before it completes, so this leaves the saved RIP open, as it does once the guest took the
/// event. The model reads an exit that interrupts the delivery of an event that the guest's own
/// INTn, INT3, or INTO raised as saving that instruction's RIP, which this can't state without the
/// guest's instructions. INTn and INT3 deliver their event as part of executing and update RIP last
/// (Vol. 3, INT and INT 3), so an exception that the delivery raises is a fault of the instruction,
/// which saves its RIP (§8.1.3). The APM says the same of the INTn intercept (Table 15-7) and of
/// INT3's and INTO's exception intercepts, INTO being an interrupt-based instruction like INT3
/// there (§15.12), but not of other exits during their delivery, such as a nested page fault.
pub open spec fn first_exit_rip_ok(
    code: u64,
    inj: u64,
    taken: bool,
    efer: u64,
    rip0: u64,
    rip: u64,
) -> bool {
    event_valid(inj) && !taken && bit(efer, 10) && rip_defined(code) ==> rip == rip0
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
