// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the events at a block's entries and exits are (`events`).

use hv_hwspec::insn::Insn;
use hv_hwspec::svm::delivery::reports;
use hv_hwspec::svm::event::{
    EVENT_EXCEPTION, EVENT_INTR, EVENT_NMI, EVENT_SOFTWARE_INT, event_error_code, event_ev,
    event_type, event_valid, event_vector,
};
use hv_hwspec::svm::exit::VMEXIT_VINTR;
use hv_virt::event::Injection;
use hv_virt::event::spec::{debug_pending, enabled_breakpoints, encoded};
use hv_virt::exit::Exit;
use hv_virt::guest::Reg;
use hv_virt::guest::spec::Guest;
use vstd::prelude::*;

use super::{OwnDebug, V_IGN_TPR, V_INTR_MASKING, V_IRQ, Window};
use crate::block::complete::{mode, next_rip};
use crate::block::entry::spec::eventinj;
use crate::decode::Decoded;
use crate::intercepts::{IRET, VINTR};

verus! {

/// EXITINTINFO `info` reports a software event: a software interrupt (TYPE 4), which INTn raises,
/// or the exception of INT3 (vector 3) or INTO (vector 4), which EXITINTINFO reports as
/// exceptions (TYPE 3) (APM Vol. 2 §15.7.2, Table 15-1; hv-hwspec's `delivery_interrupted`).
pub open spec fn soft(info: u64) -> bool {
    ||| event_type(info) == EVENT_SOFTWARE_INT
    ||| event_type(info) == EVENT_EXCEPTION && (event_vector(info) == 3 || event_vector(info) == 4)
}

/// The exit with EXITINTINFO `info` interrupted the delivery of guest `g`'s injection, which
/// entered at RIP `entry_rip` and exited at RIP `rip`: EXITINTINFO reports it (`delivery::reports`)
/// and either the block intercepts every event of its kind before its delivery (every NMI, and with
/// the INTR intercept, a child's, every interrupt, since VINTR comes with V_IRQ), which makes it a
/// fact (hv-hwspec's `delivery::proofs::lemma_untaken_injection`, as
/// `proofs::lemma_untaken_intercepted` applies it), or the guest is still where the entry left it,
/// KVM's test (`kvm_premise`, `proofs::lemma_untaken_sound`): a delivery that the guest took would
/// have moved it to its handler, unless the handler raised the same event at the same RIP before
/// the exit.
pub open spec fn untaken(g: Guest, entry_rip: u64, rip: u64, info: u64) -> bool {
    let intercepted = event_type(info) == EVENT_NMI || (event_type(info) == EVENT_INTR
        && g.intercepts.external_interrupt);
    &&& g.injection is Some
    &&& reports(info, eventinj(g.injection))
    &&& intercepted || rip == entry_rip
}

/// KVM's premise, the one that `untaken` rests on beyond hv-hwspec's model of event delivery
/// (`proofs::lemma_untaken_sound`), at the first exit after a VMRUN that loaded RIP `entry_rip`
/// and injected EVENTINJ `inj`, saving RIP `rip` and EXITINTINFO `info`, where `taken` is whether
/// the guest took the injection: if the exit reports the injected event at the RIP that VMRUN
/// loaded, the guest didn't take it. That is, it didn't take it and then raise the same event at
/// the same RIP within the run, which the model leaves open for the events that no intercept stops
/// before their delivery.
pub open spec fn kvm_premise(inj: u64, info: u64, taken: bool, entry_rip: u64, rip: u64) -> bool {
    reports(info, inj) && rip == entry_rip ==> !taken
}

/// The exit with EXITINTINFO `info` interrupted the delivery of a software event of guest `g`'s
/// own (not `untaken`), whose redelivery takes the length of the instruction at RIP, which a fault
/// during the delivery leaves there (§8.1.3, §15.9, §15.12; hv-hwspec's `first_exit_rip_ok`).
pub open spec fn needs_insn(g: Guest, entry_rip: u64, rip: u64, info: u64) -> bool {
    &&& event_valid(info)
    &&& soft(info)
    &&& !untaken(g, entry_rip, rip, info)
}

/// Decoded instruction `d` raises the software event that EXITINTINFO `info` reports: INT n for
/// vector n's software interrupt, INT3 for #BP, and INTO for #OF, without LOCK, with which they'd
/// raise #UD instead.
pub open spec fn insn_matches(info: u64, d: Decoded) -> bool {
    !d.lock && match d.insn {
        Insn::IntN(n) => event_type(info) == EVENT_SOFTWARE_INT && n as u64 == event_vector(info),
        Insn::Int3 => event_type(info) == EVENT_EXCEPTION && event_vector(info) == 3,
        Insn::Into => event_type(info) == EVENT_EXCEPTION && event_vector(info) == 4,
        _ => false,
    }
}

/// The event whose delivery an exit with EXITINTINFO `info` interrupted, as hv redelivers it: none
/// unless V is set (§15.7.2); an interrupt or an NMI; a software event with the length of `insn`,
/// the instruction that raised it (`needs_insn`), and 0 without one; and otherwise an exception,
/// with its error code if EV is set. The processor reports no other TYPE.
pub open spec fn interrupted(info: u64, insn: Option<Decoded>) -> Option<Injection> {
    let vector = event_vector(info) as u8;
    if !event_valid(info) {
        None
    } else if event_type(info) == EVENT_INTR {
        Some(Injection::Interrupt { vector })
    } else if event_type(info) == EVENT_NMI {
        Some(Injection::Nmi)
    } else if soft(info) {
        let insn_len = soft_len(insn);
        let exception = event_type(info) == EVENT_EXCEPTION;
        Some(Injection::Software { vector, insn_len, exception })
    } else {
        let error_code = if event_ev(info) {
            Some(event_error_code(info) as u32)
        } else {
            None
        };
        Some(Injection::Exception { vector, error_code })
    }
}

/// The length of the instruction `insn` that raised a software event (`interrupted`), and 0
/// without one.
pub open spec fn soft_len(insn: Option<Decoded>) -> u8 {
    match insn {
        Some(d) => d.len,
        None => 0,
    }
}

/// EXITINTINFO `info` in VMX's IDT-vectoring format (Intel SDM Vol. 3C §30.2.4), which hv-spec's
/// exit report holds (`exit::ExitInfo::idt_vectoring_info`): 0 unless V is set, and otherwise V,
/// the vector, and the interruption type that VMX gives the event that `interrupted` redelivers:
/// an interrupt (0) or an NMI (2) as itself, a software interrupt (4) as itself, INT3's and INTO's
/// exceptions as software exceptions (6), and every other TYPE as a hardware exception (3), with
/// EV as its error-code bit (bit 11). hv-virt's `event::spec::vectored` decodes it back as
/// `interrupted` decodes `info` (`proofs::lemma_interrupted_vectored`).
pub open spec fn idt_vectoring(info: u64) -> u32 {
    let kind: u32 = if event_type(info) == EVENT_INTR {
        0
    } else if event_type(info) == EVENT_NMI {
        2
    } else if soft(info) {
        if event_type(info) == EVENT_SOFTWARE_INT {
            4
        } else {
            6
        }
    } else {
        3
    };
    let ev: u32 = if kind == 3 && event_ev(info) {
        0x800
    } else {
        0
    };
    if !event_valid(info) {
        0
    } else {
        0x8000_0000u32 | ev | (kind << 8u32) | (event_vector(info) as u32)
    }
}

/// The event whose delivery the exit of guest `g` interrupted (`Block::note_exit`), entering at
/// `entry_rip` and exiting at `rip` with EXITINTINFO `info` and instruction `insn`: its injection,
/// as planned, if `untaken`, and else what EXITINTINFO reports (`interrupted`). Some exactly when
/// V is set, as hv-virt's `ExitInfo::interrupted` asks (`proofs::lemma_interrupted_iff_valid`).
pub open spec fn exit_interrupted(
    g: Guest,
    entry_rip: u64,
    rip: u64,
    info: u64,
    insn: Option<Decoded>,
) -> Option<Injection> {
    if untaken(g, entry_rip, rip, info) {
        g.injection
    } else {
        interrupted(info, insn)
    }
}

/// The IDT-vectoring information and error code, in VMX's format, of the delivery that the exit of
/// guest `g` cut short, entering at `entry_rip` and exiting at `rip` with EXITINTINFO `info`
/// (`exit_interrupted`): the injection's own (hv-virt's `event::spec::encoded`) if `untaken`,
/// which EXITINTINFO then reports, and otherwise EXITINTINFO's VMX form (`idt_vectoring`) with its
/// error code. hv-spec's report of the exit holds them (`exit::spec::report`), and they give the
/// event (`proofs::lemma_exit_vectoring`).
pub open spec fn exit_vectoring(g: Guest, entry_rip: u64, rip: u64, info: u64) -> (u32, u32) {
    if untaken(g, entry_rip, rip, info) {
        encoded(g.injection)
    } else {
        (idt_vectoring(info), event_error_code(info) as u32)
    }
}

/// Guest `g` blocks NMIs after its exit (as for `exit_interrupted`): it did before, or it took an
/// injected NMI, until the handler's IRET completes. An NMI cut short (`untaken`) leaves them
/// unblocked, as hv-virt's `Interruptibility::nmi_blocked` asks.
pub open spec fn exit_nmi_blocked(g: Guest, entry_rip: u64, rip: u64, info: u64) -> bool {
    g.nmi_blocked || (g.injection == Some(Injection::Nmi) && !untaken(g, entry_rip, rip, info))
}

/// Guest `g`'s entry injects a software event: INT n, INT3, INTO, or ICEBP's #DB, each of which
/// pushes the RIP past its instruction.
pub open spec fn software(g: Guest) -> bool {
    g.injection matches Some(Injection::Software { .. })
}

/// The RIP at which guest `g`'s entry enters: past the instruction of a software injection, which
/// then pushes it as the instruction would, since VMRUN pushes RIP for it on a processor without
/// the next-RIP save (svm-events-and-paging.md, "Software interrupts and exceptions"; hv-hwspec's
/// `delivery::injected_return_ok`), and RIP otherwise.
pub open spec fn injected_rip(g: Guest) -> u64 {
    match g.injection {
        Some(Injection::Software { insn_len, .. }) => next_rip(mode(g), g.reg(Reg::Rip), insn_len),
        _ => g.reg(Reg::Rip),
    }
}

/// The exit of guest `g`, which entered at RIP `entry_rip` and exited at RIP `rip` with
/// EXITINTINFO `info`, puts RIP back where the entry advanced it from (KVM's rule): the entry
/// injected a software event, the exit interrupted the delivery of an exception or a software
/// event, and the guest is still where the entry left it. That's the injection cut short, which hv
/// injects again (`untaken`), or an exception that its delivery raised, such as a #NP on the gate,
/// which pushes the instruction's own RIP when hv delivers it.
pub open spec fn rewinds(g: Guest, entry_rip: u64, rip: u64, info: u64) -> bool {
    &&& software(g)
    &&& event_valid(info)
    &&& event_type(info) == EVENT_EXCEPTION || event_type(info) == EVENT_SOFTWARE_INT
    &&& rip == entry_rip
}

/// Guest `g` with RIP `rip` if `rewind`, as an exit that rewinds leaves it (`rewinds`).
pub open spec fn rewound(g: Guest, rewind: bool, rip: u64) -> Guest {
    if rewind {
        g.with_reg(Reg::Rip, rip)
    } else {
        g
    }
}

/// The window that an exit with code `code` reports open: the interrupt window at VMEXIT_VINTR,
/// which exits only while the block asks for that window (`window_intercepts`). The IRET exit
/// starts the step that ends NMI blocking instead (V9d, V10).
pub open spec fn window_exit(code: u64) -> Option<Exit> {
    if code == VMEXIT_VINTR {
        Some(Exit::InterruptWindow)
    } else {
        None
    }
}

/// The virtual-interrupt word (060h) with which guest `g`'s block enters (§15.21):
/// - V_INTR_MASKING for a block with the INTR intercept, a child's, so that neither its RFLAGS.IF
///   nor its CR8 can hold off the physical interrupt that ends its run
///   (docs/architecture/svm-control-blocks.md, "Bounded runs"). The root's blocks run without it,
///   and take interrupts natively;
/// - for an interrupt window, a virtual interrupt that ignores V_TPR, which the VINTR intercept
///   (`window_intercepts`) turns into an exit as soon as the guest can take it, with RFLAGS.IF set
///   and no interrupt shadow (hv-hwspec's `delivery::virtual_interrupt_eligible`).
///
/// V_TPR is 0: a child's CR8 accesses exit, and the root's CR8 is the processor's.
pub open spec fn virtual_interrupt(g: Guest) -> u64 {
    let masking = if g.intercepts.external_interrupt {
        V_INTR_MASKING
    } else {
        0
    };
    let window = if g.interrupt_window {
        V_IRQ | V_IGN_TPR
    } else {
        0
    };
    masking | window
}

/// What guest `g`'s entry adds to the intercept vectors at 00Ch and 010h, while its block steps it
/// over an IRET if `iret_step`:
/// - VINTR, for an interrupt window;
/// - IRET, while hv tracks a blocked NMI, or injects an NMI, whose handler may return in the same
///   run, but not for the step over the IRET, which runs it. Its exit starts the step that ends
///   NMI blocking (svm-events-and-paging.md, "Events without virtual NMIs").
///
/// Nothing at 010h.
pub open spec fn window_intercepts(g: Guest, iret_step: bool) -> (u32, u32) {
    let vintr = if g.interrupt_window {
        VINTR
    } else {
        0
    };
    let iret = if (g.nmi_blocked || g.injection == Some(Injection::Nmi)) && !iret_step {
        IRET
    } else {
        0
    };
    (vintr | iret, 0)
}

/// What the NMI window needs at guest `g`'s entry (svm-events-and-paging.md, "Events without
/// virtual NMIs"). The window opens once hv tracks no blocked NMI, no interrupt shadow holds, and
/// no event is being delivered:
/// - `Wait` if the block didn't ask for it; while hv tracks a blocked NMI, whose IRET's intercept
///   and step end the blocking (`window_intercepts`), a step that a gate check held back included;
///   and for a planned NMI, whose delivery blocks NMIs, so that the IRET path follows;
/// - `Kick` for any other planned event: the guest exits right after its delivery, which also ends
///   any interrupt shadow, and the run path checks again (`window_open`);
/// - `Shadow` for an interrupt shadow with nothing planned: a step over the instruction that it
///   covers;
/// - `Open` otherwise.
pub open spec fn window_at_entry(g: Guest) -> Window {
    if !g.nmi_window || g.nmi_blocked {
        Window::Wait
    } else {
        match g.injection {
            Some(Injection::Nmi) => Window::Wait,
            Some(_) => Window::Kick,
            None => if g.shadow {
                Window::Shadow
            } else {
                Window::Open
            },
        }
    }
}

/// DR6 value `dr6` as the delivery of the debug exceptions `pending` (`Reg::PendingDebug`: B0 to
/// B3 in bits 3:0, a single step in bit 4) leaves it, with DR7 `dr7` (APM Vol. 2 §13.1.1.3): a
/// breakpoint that DR7 enables rewrites B3 to B0 to exactly the enabled breakpoints detected, and
/// a single step sets BS (bit 14) and leaves B3 to B0. Bits 15:13 are sticky, so nothing clears
/// them, and DR7.GD stays, since the processor clears it only for a general-detect #DB (§13.1.3.5).
pub open spec fn debug_payload(dr6: u64, pending: u64, dr7: u64) -> u64 {
    let hits = pending & enabled_breakpoints(dr7) & 0xf;
    let b = if hits != 0 {
        (dr6 & !0xfu64) | hits
    } else {
        dr6
    };
    if pending & 0x10 != 0 {
        b | 0x4000
    } else {
        b
    }
}

/// What an entry of guest `g` does with the guest's pending debug exceptions (`Block::take_debug`;
/// svm-events-and-paging.md, "A pending debug exception"), which the VMCB has no field for:
/// - `Nothing` where no bit is set;
/// - `Discarded` where none is one that an entry delivers (hv-virt's `event::debug_pending`),
///   whatever is planned. They're breakpoints that DR7 doesn't enable, which VMX's exit clears (SDM
///   Vol. 3C §30.3.4), so that none waits for DR7 to enable it later.
///
/// Where an entry delivers one, with nothing planned, as hv-virt's plan leaves it then:
/// - `Refused` under an interrupt shadow: VMX's entry holds the #DB until after the next
///   instruction under blocking by MOV SS, and delivers it under blocking by STI (§29.7.3), and the
///   view's one shadow bit can't tell the two apart;
/// - `Intercepted` where the block intercepts #DB: VMX delivers the #DB after its entry, and it
///   exits at once, so the run reports it without an entry, as hv-svm's own #DB intercept does;
/// - `Injected` otherwise: the entry injects the #DB.
///
/// With a delivery planned:
/// - `Refused` for a software event under an interrupt shadow: VMX's entry keeps the #DB under
///   blocking by MOV SS and discards it under blocking by STI;
/// - `Discarded` otherwise: the delivery's entry discards every bit, enabled or not, as VMX's does.
pub open spec fn own_debug(g: Guest) -> OwnDebug {
    let (pending, dr7) = (g.reg(Reg::PendingDebug), g.reg(Reg::Dr7));
    if pending == 0 {
        OwnDebug::Nothing
    } else if !debug_pending(pending, dr7) {
        OwnDebug::Discarded
    } else {
        match g.injection {
            None => if g.shadow {
                OwnDebug::Refused
            } else if g.intercepts.exceptions & 2 != 0 {
                OwnDebug::Intercepted
            } else {
                OwnDebug::Injected
            },
            Some(i) => if i is Software && g.shadow {
                OwnDebug::Refused
            } else {
                OwnDebug::Discarded
            },
        }
    }
}

/// The #DB that an entry injects for a pending debug exception: a hardware exception, vector 1,
/// with no error code.
pub open spec fn debug_injection() -> Injection {
    Injection::Exception { vector: 1, error_code: None }
}

/// Guest `g` once `Block::take_debug` has taken its pending debug exception (`own_debug`): an
/// injected #DB is planned, with DR6 as its delivery leaves it, an intercepted one leaves DR6 as
/// its detection does before the intercept (APM Vol. 2 §15.12.2), and a discarded one is gone. The
/// windows stay.
pub open spec fn debug_taken(g: Guest) -> Guest {
    let (pending, dr7) = (g.reg(Reg::PendingDebug), g.reg(Reg::Dr7));
    match own_debug(g) {
        OwnDebug::Injected => Guest {
            injection: Some(debug_injection()),
            ..g.with_reg(Reg::Dr6, debug_payload(g.reg(Reg::Dr6), pending, dr7)).with_reg(
                Reg::PendingDebug,
                0,
            )
        },
        OwnDebug::Intercepted => g.with_reg(
            Reg::Dr6,
            debug_payload(g.reg(Reg::Dr6), pending, dr7),
        ).with_reg(Reg::PendingDebug, 0),
        OwnDebug::Discarded => g.with_reg(Reg::PendingDebug, 0),
        _ => g,
    }
}

/// Whether guest `g`'s NMI window is open: the block asked for it, hv tracks no blocked NMI, no
/// interrupt shadow holds, and no event is planned. After an exit, that includes the event whose
/// delivery the exit interrupted, once the run path plans it again (`Block::note_exit`).
pub open spec fn window_open(g: Guest) -> bool {
    g.nmi_window && !g.nmi_blocked && !g.shadow && g.injection is None
}

} // verus!
