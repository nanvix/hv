// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The bit-level facts that the events' code takes from hv-hwspec's formats, what V10's run path
//! takes from the exit's events, and the events' rules as hv-hwspec's model of event delivery
//! (`svm::delivery`) gives them for the VMCB that an entry composes (`entry::spec::at_vmrun`):
//! - an exit's report of the injection's delivery, cut short (`spec::untaken`):
//!   `lemma_untaken_intercepted` for an NMI and a child's interrupt, which the intercepts make
//!   certain, with `lemma_untaken_exact` and `lemma_nmi_blocked_taken` for those injections;
//!   `lemma_untaken_sound` for every event, given KVM's premise (`spec::kvm_premise`); and
//!   `lemma_untaken_complete`, the other direction, in long mode;
//! - the interrupt window (`spec::virtual_interrupt`, `spec::window_intercepts`):
//!   `lemma_window_rule`;
//! - an injection's return address (`spec::injected_rip`): `lemma_return_rule`.

use hv_hwspec::bits::bit;
use hv_hwspec::svm::caps::{SvmCaps, nrips};
use hv_hwspec::svm::delivery::proofs::{lemma_return_fixed, lemma_untaken_injection, lemma_window};
use hv_hwspec::svm::delivery::{
    delivery_exits, first_exit_info_ok, first_exit_rip_ok, first_exit_source_ok,
    injected_return_ok, interrupt_shadow, reports, virtual_interrupt_eligible,
};
use hv_hwspec::svm::event::{
    EVENT_INTR, EVENT_NMI, event_error_code, event_ev, event_type, event_valid, event_vector,
};
use hv_hwspec::svm::exit::{VMEXIT_INTR, VMEXIT_NMI, VMEXIT_VINTR, intercepted, rip_defined};
use hv_spec::exit as model;
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::event::proofs::{lemma_encoded, lemma_vectored};
use hv_virt::event::spec::{cut_len, interruption, vectored};
use hv_virt::exit::Exit;
use hv_virt::guest::Reg;
use hv_virt::guest::spec::Guest;
use vstd::prelude::*;

use super::spec::{
    exit_interrupted, exit_nmi_blocked, exit_vectoring, idt_vectoring, injected_rip, interrupted,
    kvm_premise, soft, soft_len, software, untaken, window_exit, window_intercepts,
};
use super::{V_IGN_TPR, V_INTR_MASKING, V_IRQ};
use crate::block::Block;
use crate::block::entry::spec::{at_vmrun, entered, eventinj};
use crate::block::exit::spec::{report, vectors};
use crate::decode::Decoded;
use crate::intercepts::spec::{flag, vectors as intercept_vectors};
use crate::intercepts::{ALWAYS3, HLT, INTR, IRET, NMI, PAUSE, RDPMC, SMI, VINTR};
use crate::view::spec::cr_intercepts;

verus! {

/// The event that an exit reports interrupted (`Block::note_exit`) is some exactly when its
/// EXITINTINFO's V is set, as hv-virt's `ExitInfo::interrupted` asks.
pub proof fn lemma_interrupted_iff_valid(
    g: Guest,
    entry_rip: u64,
    rip: u64,
    info: u64,
    insn: Option<Decoded>,
)
    ensures
        (exit_interrupted(g, entry_rip, rip, info, insn) is Some) == event_valid(info),
{
}

/// The fields of event field `e`, an EXITINTINFO or an EVENTINJ, in hv-hwspec's `svm::event`, as
/// the events' code reads them: V (bit 31), TYPE (bits 10:8), the vector (7:0), EV (bit 11), and
/// the error code (63:32).
pub proof fn lemma_fields(e: u64)
    ensures
        event_valid(e) == (e & 0x8000_0000 != 0),
        event_type(e) == (e >> 8) & 7,
        event_vector(e) == e & 0xff,
        event_ev(e) == (e & 0x800 != 0),
        event_error_code(e) == e >> 32,
{
    assert(e & (1u64 << 31u64) == e & 0x8000_0000u64) by (bit_vector);
    assert(e & (1u64 << 11u64) == e & 0x800u64) by (bit_vector);
    assert((e & ((u64::MAX >> 53u64) & (u64::MAX << 8u64))) >> 8u64 == (e >> 8u64) & 7u64)
        by (bit_vector);
    assert((e & ((u64::MAX >> 56u64) & (u64::MAX << 0u64))) >> 0u64 == e & 0xffu64) by (bit_vector);
    assert((e & ((u64::MAX >> 0u64) & (u64::MAX << 32u64))) >> 32u64 == e >> 32u64) by (bit_vector);
}

/// The interrupt shadow of interrupt-state word `s` (068h) is its bit 0.
pub proof fn lemma_shadow(s: u64)
    ensures
        interrupt_shadow(s) == (s & 1 != 0),
{
    assert(s & (1u64 << 0u64) == s & 1u64) by (bit_vector);
}

/// The event that EXITINTINFO `info` reports interrupted, as hv redelivers it (`spec::interrupted`),
/// is the one that its VMX form (`spec::idt_vectoring`) gives as VMX's IDT-vectoring information
/// (hv-virt's `event::spec::vectored`), with its error code and the length of the instruction
/// `insn` that raised a software event. So hv-spec's `exit::cut_short` of a report with those
/// fields is the event's redelivery (hv-virt's `event::proofs::lemma_vectored`).
pub proof fn lemma_interrupted_vectored(info: u64, insn: Option<Decoded>)
    ensures
        interrupted(info, insn) == vectored(
            idt_vectoring(info),
            event_error_code(info) as u32,
            soft_len(insn),
        ),
{
    lemma_fields(info);
    let v = idt_vectoring(info);
    let (kind, vector) = ((info >> 8u64) & 7, info & 0xff);
    if event_valid(info) {
        let k: u32 = if kind == 0 {
            0
        } else if kind == 2 {
            2
        } else if soft(info) {
            if kind == 4 {
                4
            } else {
                6
            }
        } else {
            3
        };
        let ev: u32 = if k == 3 && info & 0x800 != 0 {
            0x800
        } else {
            0
        };
        let x = vector as u32;
        assert(vector < 0x100) by (bit_vector)
            requires
                vector == info & 0xff,
        ;
        assert(v == 0x8000_0000u32 | ev | (k << 8u32) | x);
        assert(v & 0x8000_0000 != 0 && (v >> 8u32) & 7 == k && v & 0xff == x && (v & 0x800 != 0)
            == (ev != 0)) by (bit_vector)
            requires
                v == 0x8000_0000u32 | ev | (k << 8u32) | x,
                k < 8,
                x < 0x100,
                ev == 0 || ev == 0x800,
        ;
        assert((x & 0xff) as u8 == vector as u8) by (bit_vector)
            requires
                x == vector as u32,
                vector < 0x100,
        ;
    } else {
        assert(0u32 & 0x8000_0000 == 0) by (bit_vector);
    }
}

/// The IDT-vectoring information and error code of an exit's delivery cut short
/// (`spec::exit_vectoring`) report the event that the exit interrupted (`spec::exit_interrupted`;
/// `exit::spec::vectors`): the planned injection's own encoding gives it back if `untaken`
/// (hv-virt's `event::proofs::lemma_encoded`), and EXITINTINFO's VMX form does otherwise
/// (`lemma_interrupted_vectored`), with a software event's length as far as its pending
/// interruption holds it.
pub proof fn lemma_exit_vectoring(
    g: Guest,
    entry_rip: u64,
    rip: u64,
    info: u64,
    insn: Option<Decoded>,
)
    ensures
        vectors(
            exit_vectoring(g, entry_rip, rip, info),
            exit_interrupted(g, entry_rip, rip, info, insn),
        ),
{
    let (v, i) = (
        exit_vectoring(g, entry_rip, rip, info),
        exit_interrupted(g, entry_rip, rip, info, insn),
    );
    assert forall|len: u8|
        len <= 15 && (i matches Some(Injection::Software { .. }) ==> len == cut_len(
            i,
        )) implies model::cut_short(#[trigger] report(v, len)) == interruption(i) as int by {
        lemma_vectored(report(v, len), v.0, v.1, len);
        if untaken(g, entry_rip, rip, info) {
            lemma_encoded(i, len);
        } else {
            lemma_interrupted_vectored(info, insn);
        }
        if let Some(Injection::Software { insn_len, .. }) = i {
            assert(len & 0xf == insn_len & 0xf) by (bit_vector)
                requires
                    len == insn_len & 0xf,
            ;
        }
    }
}

/// EVENTINJ for injection `i` (`entry::spec::eventinj`) is valid exactly when an event is planned,
/// with an NMI's TYPE for an NMI and an interrupt's for an interrupt.
proof fn lemma_eventinj(i: Option<Injection>)
    ensures
        event_valid(eventinj(i)) == i is Some,
        i == Some(Injection::Nmi) ==> event_type(eventinj(i)) == EVENT_NMI,
        i matches Some(Injection::Interrupt { .. }) ==> event_type(eventinj(i)) == EVENT_INTR,
{
    lemma_fields(eventinj(i));
    match i {
        None => assert(0u64 & 0x8000_0000 == 0) by (bit_vector),
        Some(Injection::Interrupt { vector }) => {
            let v = vector as u64;
            assert((0x8000_0000u64 | v) & 0x8000_0000 != 0 && ((0x8000_0000u64 | v) >> 8) & 7 == 0)
                by (bit_vector)
                requires
                    v < 0x100,
            ;
        },
        Some(Injection::Nmi) => {
            assert(0x8000_0202u64 & 0x8000_0000 != 0 && (0x8000_0202u64 >> 8) & 7 == 2)
                by (bit_vector);
        },
        Some(Injection::Exception { vector, error_code }) => {
            let v = vector as u64;
            if let Some(code) = error_code {
                let k = code as u64;
                assert(((k << 32u64) | 0x8000_0b00u64 | v) & 0x8000_0000 != 0) by (bit_vector);
            } else {
                assert((0x8000_0300u64 | v) & 0x8000_0000 != 0) by (bit_vector);
            }
        },
        Some(Injection::Software { vector, .. }) => {
            let v = vector as u64;
            assert((0x8000_0300u64 | v) & 0x8000_0000 != 0 && (0x8000_0400u64 | v) & 0x8000_0000
                != 0) by (bit_vector);
        },
    }
}

/// What the VMCB with which VMRUN enters block `b` (`at_vmrun`) does with events, whatever a step
/// adds to it: EVENTINJ is the planned injection's (`eventinj`); the NMI and INTR intercepts are on
/// wherever the block intercepts NMIs and physical interrupts (`intercepts::spec::vectors`); and
/// V_IRQ is set exactly for an interrupt window, with V_IGN_TPR and the VINTR intercept
/// (`virtual_interrupt`, `window_intercepts`).
proof fn lemma_entry_events(
    caps: SvmCaps,
    b: Block,
    invlpgb: bool,
    step: (u32, u32),
    asid: u32,
    tlb: u8,
)
    ensures
        ({
            let (c, g) = (at_vmrun(caps, b, invlpgb, step, asid, tlb).control, b.guest());
            &&& c.event_injection == eventinj(g.injection)
            &&& g.intercepts.nmi ==> intercepted(c, VMEXIT_NMI)
            &&& g.intercepts.external_interrupt ==> intercepted(c, VMEXIT_INTR)
            &&& g.interrupt_window ==> intercepted(c, VMEXIT_VINTR)
            &&& bit(c.virtual_interrupt, 8) == g.interrupt_window
            &&& g.interrupt_window ==> bit(c.virtual_interrupt, 20)
        }),
{
    let (c, g) = (at_vmrun(caps, b, invlpgb, step, asid, tlb).control, b.guest());
    let x = intercept_vectors(g.intercepts, false);
    let i = flag(g.intercepts.external_interrupt, 1);
    let n = flag(g.intercepts.nmi, 2);
    let k = flag(g.interrupt_window, 0x10);
    let j = flag(
        (g.nmi_blocked || g.injection == Some(Injection::Nmi)) && !b.spec_iret_step(),
        IRET,
    );
    let p = flag(g.intercepts.rdpmc, RDPMC) | flag(g.intercepts.pause, PAUSE) | flag(
        g.intercepts.hlt,
        HLT,
    );
    let q = cr_intercepts(g.cr0_owned, g.cr4_owned, g.reg(Reg::Cr0), g.reg(Reg::Cr4)).1;
    let (m, a, s, t) = (c.intercept_misc1, ALWAYS3, flag(b.placement().child, SMI), step.1);
    assert(INTR == 1u32 && NMI == 2u32 && VINTR == 0x10u32) by (compute_only);
    assert(x.misc1 == (a | (i | n)) | p);
    assert(window_intercepts(g, b.spec_iret_step()).0 == k | j);
    assert(m == (((a | (i | n)) | p) | q | (k | j) | s) | t);
    assert((n == 2 ==> (m as u64) & (1u64 << 1u64) != 0) && (i == 1 ==> (m as u64) & (1u64 << 0u64)
        != 0) && (k == 0x10 ==> (m as u64) & (1u64 << 4u64) != 0)) by (bit_vector)
        requires
            m == (((a | (i | n)) | p) | q | (k | j) | s) | t,
    ;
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
    let vi = c.virtual_interrupt;
    assert(V_INTR_MASKING == 0x100_0000u64 && V_IRQ | V_IGN_TPR == 0x10_0100u64) by (compute_only);
    assert(vi == masking | window);
    assert((vi & (1u64 << 8u64) != 0) == (window != 0) && (window != 0 ==> vi & (1u64 << 20u64)
        != 0)) by (bit_vector)
        requires
            vi == masking | window,
            masking == 0 || masking == 0x100_0000,
            window == 0 || window == 0x10_0100,
    ;
}

/// `spec::untaken`'s rule for the events that the intercepts make certain, at the first exit after
/// VMRUN entered block `b` (`at_vmrun`), as hv-hwspec's model of event delivery gives it
/// (`lemma_untaken_injection`), where `taken` is whether the guest took the injection: an exit
/// whose EXITINTINFO reports an NMI's delivery, or, in a block that intercepts physical interrupts,
/// a child's, an interrupt's, interrupted the injection, which the guest didn't take. Every block
/// intercepts NMIs (hv-virt's `block::spec::controls_wf`), and such a block sets V_IRQ only with
/// the VINTR intercept (`lemma_entry_events`), so its guest receives no other event of that kind.
pub proof fn lemma_untaken_intercepted(
    caps: SvmCaps,
    b: Block,
    invlpgb: bool,
    step: (u32, u32),
    asid: u32,
    tlb: u8,
    info: u64,
    taken: bool,
    entry_rip: u64,
    rip: u64,
)
    requires
        ({
            let v = at_vmrun(caps, b, invlpgb, step, asid, tlb);
            &&& first_exit_info_ok(v.control.event_injection, info, taken)
            &&& first_exit_source_ok(v.control, v.control.event_injection, info, taken)
        }),
        b.guest().intercepts.nmi,
        event_valid(info),
        event_type(info) == EVENT_NMI || event_type(info) == EVENT_INTR
            && b.guest().intercepts.external_interrupt,
    ensures
        !taken,
        untaken(b.guest(), entry_rip, rip, info),
{
    let v = at_vmrun(caps, b, invlpgb, step, asid, tlb);
    let inj = v.control.event_injection;
    lemma_entry_events(caps, b, invlpgb, step, asid, tlb);
    assert(delivery_exits(v.control, info));
    lemma_untaken_injection(v.control, 0, inj, info, taken, v.save.efer, v.save.rip, v.save.rip);
    lemma_eventinj(b.guest().injection);
}

/// For an injected NMI, or an interrupt that a child's block injects, `spec::untaken` is exactly
/// that the guest didn't take it, at the first exit after VMRUN entered block `b` (`at_vmrun`):
/// EXITINTINFO reports it until the guest takes it (`delivery::first_exit_info_ok`), and its report
/// is that untaken injection's (`lemma_untaken_intercepted`).
pub proof fn lemma_untaken_exact(
    caps: SvmCaps,
    b: Block,
    invlpgb: bool,
    step: (u32, u32),
    asid: u32,
    tlb: u8,
    info: u64,
    taken: bool,
    entry_rip: u64,
    rip: u64,
)
    requires
        ({
            let v = at_vmrun(caps, b, invlpgb, step, asid, tlb);
            &&& first_exit_info_ok(v.control.event_injection, info, taken)
            &&& first_exit_source_ok(v.control, v.control.event_injection, info, taken)
        }),
        b.guest().intercepts.nmi,
        b.guest().injection == Some(Injection::Nmi) || (b.guest().injection matches Some(
            Injection::Interrupt { .. },
        ) && b.guest().intercepts.external_interrupt),
    ensures
        untaken(b.guest(), entry_rip, rip, info) == !taken,
{
    let inj = at_vmrun(caps, b, invlpgb, step, asid, tlb).control.event_injection;
    lemma_entry_events(caps, b, invlpgb, step, asid, tlb);
    lemma_eventinj(b.guest().injection);
    if !taken || untaken(b.guest(), entry_rip, rip, info) {
        assert(reports(info, inj));
        lemma_untaken_intercepted(caps, b, invlpgb, step, asid, tlb, info, taken, entry_rip, rip);
    }
}

/// An NMI that the guest took blocks NMIs after the exit (`spec::exit_nmi_blocked`), and one whose
/// delivery the exit cut short doesn't, at the first exit after VMRUN entered block `b` with an
/// injected NMI (`lemma_untaken_exact`), as hv-hwspec's model of event delivery says: the delivery
/// of an NMI blocks NMIs until an IRET completes.
pub proof fn lemma_nmi_blocked_taken(
    caps: SvmCaps,
    b: Block,
    invlpgb: bool,
    step: (u32, u32),
    asid: u32,
    tlb: u8,
    info: u64,
    taken: bool,
    entry_rip: u64,
    rip: u64,
)
    requires
        ({
            let v = at_vmrun(caps, b, invlpgb, step, asid, tlb);
            &&& first_exit_info_ok(v.control.event_injection, info, taken)
            &&& first_exit_source_ok(v.control, v.control.event_injection, info, taken)
        }),
        b.guest().intercepts.nmi,
        b.guest().injection == Some(Injection::Nmi),
    ensures
        exit_nmi_blocked(b.guest(), entry_rip, rip, info) == (b.guest().nmi_blocked || taken),
{
    lemma_untaken_exact(caps, b, invlpgb, step, asid, tlb, info, taken, entry_rip, rip);
}

/// `spec::untaken`'s rule for every event, at the first exit after VMRUN entered block `b`
/// (`at_vmrun`): a report of the injected event means that the guest didn't take it, given KVM's
/// premise (`spec::kvm_premise`) where no intercept makes it certain (`lemma_untaken_intercepted`):
/// that the guest, still at the RIP that VMRUN loaded, didn't take the injection and then raise the
/// same event there within the run. hv-hwspec's model leaves that open.
pub proof fn lemma_untaken_sound(
    caps: SvmCaps,
    b: Block,
    invlpgb: bool,
    step: (u32, u32),
    asid: u32,
    tlb: u8,
    info: u64,
    taken: bool,
    rip: u64,
)
    requires
        ({
            let v = at_vmrun(caps, b, invlpgb, step, asid, tlb);
            &&& first_exit_info_ok(v.control.event_injection, info, taken)
            &&& first_exit_source_ok(v.control, v.control.event_injection, info, taken)
            &&& kvm_premise(v.control.event_injection, info, taken, v.save.rip, rip)
        }),
        b.guest().intercepts.nmi,
    ensures
        untaken(b.guest(), at_vmrun(caps, b, invlpgb, step, asid, tlb).save.rip, rip, info)
            ==> !taken,
{
    let v = at_vmrun(caps, b, invlpgb, step, asid, tlb);
    lemma_entry_events(caps, b, invlpgb, step, asid, tlb);
    if untaken(b.guest(), v.save.rip, rip, info) && rip != v.save.rip {
        lemma_untaken_intercepted(caps, b, invlpgb, step, asid, tlb, info, taken, v.save.rip, rip);
    }
}

/// The other direction of `spec::untaken`'s rule, from hv-hwspec's model alone: at the first exit
/// after VMRUN entered block `b` (`at_vmrun`) in long mode with an injection that the guest didn't
/// take, the exit reports it (`delivery::first_exit_info_ok`) and, if it saves a defined RIP
/// (`exit::rip_defined`: not an intercepted #DF's), the guest is still at the RIP that VMRUN loaded
/// (`delivery::first_exit_rip_ok`), so hv injects it again. Elsewhere the model leaves RIP open,
/// since a delivery through a task gate moves it before it completes, and an intercepted #DF
/// saves an undefined one.
pub proof fn lemma_untaken_complete(
    caps: SvmCaps,
    b: Block,
    invlpgb: bool,
    step: (u32, u32),
    asid: u32,
    tlb: u8,
    code: u64,
    info: u64,
    taken: bool,
    rip: u64,
)
    requires
        ({
            let v = at_vmrun(caps, b, invlpgb, step, asid, tlb);
            &&& first_exit_info_ok(v.control.event_injection, info, taken)
            &&& first_exit_rip_ok(
                code,
                v.control.event_injection,
                taken,
                v.save.efer,
                v.save.rip,
                rip,
            )
            &&& bit(v.save.efer, 10) && rip_defined(code)
        }),
        b.guest().injection is Some,
        !taken,
    ensures
        untaken(b.guest(), at_vmrun(caps, b, invlpgb, step, asid, tlb).save.rip, rip, info),
{
    lemma_entry_events(caps, b, invlpgb, step, asid, tlb);
    lemma_eventinj(b.guest().injection);
}

/// The interrupt window's rule (`spec::virtual_interrupt`, `spec::window_intercepts`), as
/// hv-hwspec's model of virtual interrupts gives it (`lemma_window`): VMRUN's VMCB for block `b`
/// (`at_vmrun`) requests, for an interrupt window, a virtual interrupt that ignores the TPR, which
/// is eligible exactly where the guest can take a maskable interrupt, GIF and RFLAGS.IF set and no
/// interrupt shadow, and its VINTR intercept exits there, which reports the window
/// (`spec::window_exit`); without the window, it requests none.
pub proof fn lemma_window_rule(
    caps: SvmCaps,
    b: Block,
    invlpgb: bool,
    step: (u32, u32),
    asid: u32,
    tlb: u8,
    rflags: u64,
    state: u64,
    gif: bool,
)
    ensures
        ({
            let c = at_vmrun(caps, b, invlpgb, step, asid, tlb).control;
            let eligible = virtual_interrupt_eligible(c.virtual_interrupt, rflags, state, gif);
            &&& b.guest().interrupt_window ==> intercepted(c, VMEXIT_VINTR) && eligible == (gif
                && bit(rflags, 9) && !interrupt_shadow(state))
            &&& !b.guest().interrupt_window ==> !eligible
            &&& window_exit(VMEXIT_VINTR) == Some(Exit::InterruptWindow)
        }),
{
    let c = at_vmrun(caps, b, invlpgb, step, asid, tlb).control;
    lemma_entry_events(caps, b, invlpgb, step, asid, tlb);
    if b.guest().interrupt_window {
        lemma_window(c.virtual_interrupt, rflags, state, gif);
    }
}

/// The return address of an injection (`spec::injected_rip`), as hv-hwspec's model gives it
/// (`delivery::injected_return_ok`, `lemma_return_fixed`): whatever VMRUN, entering block `b`
/// (`at_vmrun`), pushes for the injected event is the RIP that it loaded, which for a software
/// event is past its instruction. On a processor with the next-RIP save, the entry writes that RIP
/// as next RIP too (`entry::spec::entered`).
pub proof fn lemma_return_rule(
    caps: SvmCaps,
    b: Block,
    invlpgb: bool,
    step: (u32, u32),
    asid: u32,
    tlb: u8,
    ret: u64,
)
    requires
        ({
            let v = at_vmrun(caps, b, invlpgb, step, asid, tlb);
            injected_return_ok(
                v.control.event_injection,
                v.save.rip,
                v.control.next_rip,
                nrips(caps),
                ret,
            )
        }),
        b.guest().injection is Some,
    ensures
        ret == at_vmrun(caps, b, invlpgb, step, asid, tlb).save.rip,
        software(b.guest()) ==> ret == injected_rip(b.guest()),
{
    let v = at_vmrun(caps, b, invlpgb, step, asid, tlb);
    assert(v.save.rip == entered(caps, b).save.rip);
    if nrips(caps) {
        lemma_return_fixed(v.control.event_injection, v.save.rip, true, ret);
    }
}

} // verus!
