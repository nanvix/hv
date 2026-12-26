// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv decides for a stage B VP that halted, or waits for a SIPI (`apic::halt::hold`,
//! `dispatch::latch`), is hv-spec's decision for the VP's model (`exit::halt_decision` of
//! `Record::view_b`), in that activity and with its VMM's window request (T5): the decision reads
//! the record's delivery to redo, pending exception event, blocking and pending debug exception,
//! the APIC side, and the PIC's vector in the VP's run page. A latched INIT or SIPI goes first in
//! both, and the model's latches are the side's.

use vstd::arithmetic::power2::lemma2_to64;
use vstd::prelude::*;

use hv_abi_verus::register::interrupt_state;
use hv_abi_verus::register::pending_interruption::{EXTERNAL_INTERRUPT, NMI};
use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::mode::apic_wf;
use hv_hwspec::lapic::proofs::lemma_highest;
use hv_spec::abi::apic::{irr, lapic_of, nmi_pending, vlapic_events};
use hv_spec::abi::{field, reg_value};
use hv_spec::exit as model;
use hv_spec::prim::Regs;
use hv_spec::state::{Activity, Event, IrqSource, Vp};
use hv_virt::block::ControlBlock;
use hv_virt::event::spec::{debug_pending, interrupt_b, pic_alone};
use hv_virt::event::{Injection, Interruptibility};
use hv_virt::guest::Reg;

use super::alike::{blocking, lemma_blocking_held};
use super::stage_b::{lemma_view_b, lemma_view_b_regs};
use super::view::lemma_held;
use crate::apic::halt::spec::decision;
use crate::apic::halt::{Halt, Waiting};
use crate::apic::history::LocalView;
use crate::apic::latched;
use crate::apic::plan::spec::{accepts_pic, interrupt, tied_view};
use crate::child::Decided;
use crate::record::Record;
use crate::vps::regs::spec::{event_bits, interruption, pending_bits};

verus! {

/// What a halt decision reads of record `rec`'s VP beside its APIC side (`apic::halt::Waiting`),
/// with its VMM's window request `window`: its delivery to redo, whether its pending exception
/// event is set, what blocks its events, and whether its next entry delivers a debug exception
/// first.
pub open spec fn waiting<B: ControlBlock>(rec: Record<B>, window: bool) -> Waiting {
    let g = rec.block.guest();
    Waiting {
        redo: rec.redo,
        exception: rec.event0 & 1 == 1,
        state: g.interruptibility(),
        debug: debug_pending(g.reg(Reg::PendingDebug), g.reg(Reg::Dr7)),
        window,
    }
}

/// hv-spec's halt decision (`exit::Halt`) for hv's.
pub open spec fn model_halt(d: Halt) -> model::Halt {
    match d {
        Halt::Interrupt => model::Halt::Interrupt,
        Halt::Wake => model::Halt::Wake,
        Halt::Window => model::Halt::Window,
        Halt::Sleep => model::Halt::Sleep,
    }
}

/// The interrupt shadow, NMI blocking, and RFLAGS.IF, as hv-spec's fields read them from
/// registers `regs` (`exit::can_take`, `exit::delivery_pending`), are `alike::blocking`'s, for
/// values that fit 64 bits.
proof fn lemma_blocking_fields(regs: Regs)
    requires
        0 <= reg_value(regs, name::RFLAGS.0 as nat) < 0x1_0000_0000_0000_0000,
        0 <= reg_value(regs, name::INTERRUPT_STATE.0 as nat) < 0x1_0000_0000_0000_0000,
    ensures
        ({
            let state = reg_value(regs, name::INTERRUPT_STATE.0 as nat) as nat;
            let rflags = reg_value(regs, name::RFLAGS.0 as nat) as nat;
            &&& (field(state, model::INTERRUPT_SHADOW_BIT, 2) == 0) == !blocking(regs).shadow
            &&& (field(state, model::NMI_MASKED_BIT, 2) == 0) == !blocking(regs).nmi_blocked
            &&& (field(rflags, model::RFLAGS_IF_BIT, 2) == 1) == blocking(regs).interrupt_flag
        }),
{
    let r = reg_value(regs, name::RFLAGS.0 as nat) as u64;
    let s = reg_value(regs, name::INTERRUPT_STATE.0 as nat) as u64;
    lemma2_to64();
    assert(interrupt_state::INTERRUPT_SHADOW == 1 && interrupt_state::NMI_MASKED == 2)
        by (compute_only);
    assert((s % 2 == 0) == (s & 1 == 0)) by (bit_vector);
    assert(((s / 2) % 2 == 0) == (s & 2 == 0)) by (bit_vector);
    assert(((r / 512) % 2 == 1) == (r & 0x200 != 0)) by (bit_vector);
}

/// hv-spec's `exit::can_take` of an active or halted VP with registers `regs` is `blocking`'s: an
/// NMI's vector while NMIs aren't blocked, and any other while RFLAGS.IF is set, each outside an
/// interrupt shadow. A VP in any other activity takes nothing.
proof fn lemma_can_take(regs: Regs, activity: Activity, e: Event)
    requires
        0 <= reg_value(regs, name::RFLAGS.0 as nat) < 0x1_0000_0000_0000_0000,
        0 <= reg_value(regs, name::INTERRUPT_STATE.0 as nat) < 0x1_0000_0000_0000_0000,
    ensures
        model::can_take(regs, activity, e) == ((activity is Active || activity is Halted)
            && blocking(regs).can_take(
            if e.vector == 2 {
                Injection::Nmi
            } else {
                Injection::Interrupt { vector: 0 }
            },
        )),
{
    reveal(model::can_take);
    lemma_blocking_fields(regs);
}

/// TLFS pending interruption `pending_bits(kind, ..)` of a type below 8 has its pending bit, bit 0,
/// set, and its type in bits 3:1, whatever its vector, error code and instruction length.
pub(crate) proof fn lemma_pending_type(kind: u64, vector: u8, error_code: Option<u32>, insn_len: u8)
    requires
        kind < 8,
    ensures
        pending_bits(kind, vector, error_code, insn_len) & 1 == 1,
        (pending_bits(kind, vector, error_code, insn_len) >> 1u64) & 7 == kind,
{
    let len = insn_len & 0xf;
    assert(len < 16) by (bit_vector)
        requires
            len == insn_len & 0xf,
    ;
    let (l, x) = (len as u64, vector as u64);
    let e = event_bits(kind, vector, insn_len);
    assert(e & 1 == 1 && (e >> 1u64) & 7 == kind) by (bit_vector)
        requires
            e == 1u64 | (kind << 1u64) | (l << 5u64) | (x << 16u64),
            kind < 8,
            l < 16,
            x < 256,
    ;
    if let Some(code) = error_code {
        let (c, p) = (code as u64, pending_bits(kind, vector, error_code, insn_len));
        assert(p & 1 == 1 && (p >> 1u64) & 7 == kind) by (bit_vector)
            requires
                p == e | 0x10u64 | (c << 32u64),
                e & 1 == 1,
                (e >> 1u64) & 7 == kind,
        ;
    }
}

/// What hv-spec's `exit::interruption_deliverable` reads of delivery `redo`'s TLFS pending
/// interruption (`vps::regs::spec::interruption`): its pending bit is set exactly for a delivery,
/// and its type is an external interrupt's exactly for an interrupt, and an NMI's exactly for an
/// NMI.
pub(super) proof fn lemma_redo_fields(redo: Option<Injection>)
    ensures
        ({
            let p = interruption(redo) as nat;
            &&& field(p, 0, 2) == if redo is Some {
                1nat
            } else {
                0nat
            }
            &&& redo is Some ==> (field(p, 1, 8) == EXTERNAL_INTERRUPT as nat) == (
            redo matches Some(Injection::Interrupt { .. }))
            &&& redo is Some ==> (field(p, 1, 8) == NMI as nat) == (redo matches Some(
                Injection::Nmi,
            ))
        }),
{
    let p = interruption(redo);
    lemma2_to64();
    assert(p % 2 == p & 1) by (bit_vector);
    assert((p / 2) % 8 == (p >> 1u64) & 7) by (bit_vector);
    match redo {
        None => assert(0u64 & 1 == 0) by (bit_vector),
        Some(Injection::Interrupt { vector }) => lemma_pending_type(0, vector, None, 0),
        Some(Injection::Nmi) => lemma_pending_type(2, 2, None, 0),
        Some(Injection::Exception { vector, error_code }) => lemma_pending_type(
            3,
            vector,
            error_code,
            0,
        ),
        Some(Injection::Software { vector, insn_len, exception }) => lemma_pending_type(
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

/// hv-virt's `debug_pending` of pending debug exceptions `p` and DR7 `d` is hv-spec's
/// `exit::debug_delivered`: a single step, or a breakpoint that DR7 enables, locally or globally.
proof fn lemma_debug(p: u64, d: u64)
    ensures
        debug_pending(p, d) == model::debug_delivered(p as nat, d as nat),
{
    lemma2_to64();
    assert((p / 16) % 2 == (p >> 4u64) & 1) by (bit_vector);
    assert(p % 2 == p & 1) by (bit_vector);
    assert((p / 2) % 2 == (p >> 1u64) & 1) by (bit_vector);
    assert((p / 4) % 2 == (p >> 2u64) & 1) by (bit_vector);
    assert((p / 8) % 2 == (p >> 3u64) & 1) by (bit_vector);
    assert(d % 4 == d & 3) by (bit_vector);
    assert((d / 4) % 4 == (d >> 2u64) & 3) by (bit_vector);
    assert((d / 16) % 4 == (d >> 4u64) & 3) by (bit_vector);
    assert((d / 64) % 4 == (d >> 6u64) & 3) by (bit_vector);
    let b = hv_virt::event::spec::enabled_breakpoints(d);
    assert((p & (0x10u64 | b) != 0) == ((p >> 4u64) & 1 == 1 || p & 1 == 1 && d & 3 != 0 || (p
        >> 1u64) & 1 == 1 && (d >> 2u64) & 3 != 0 || (p >> 2u64) & 1 == 1 && (d >> 4u64) & 3 != 0
        || (p >> 3u64) & 1 == 1 && (d >> 6u64) & 3 != 0)) by (bit_vector)
        requires
            b == (if d & 3 != 0 {
                1u64
            } else {
                0u64
            }) | (if d & 0xc != 0 {
                2u64
            } else {
                0u64
            }) | (if d & 0x30 != 0 {
                4u64
            } else {
                0u64
            }) | (if d & 0xc0 != 0 {
                8u64
            } else {
                0u64
            }),
    ;
}

/// A stage B VP's model `vp`, active or halted, whose events and vLAPIC are APIC side `apic`'s
/// with the PIC's vector `pic` (`stage_b::lemma_view_b`), and whose blocking is `st`, has a
/// pending event that it can take now and that its vLAPIC lets through (hv-spec's `exit::wakes`'
/// second part) exactly when it has an NMI that it can take, or an interrupt
/// (`plan::spec::interrupt`) while it can take one.
proof fn lemma_event_wakes(vp: Vp, apic: LocalView, pic: Option<u8>, st: Interruptibility)
    requires
        tied_view(apic),
        vp.events == match pic {
            Some(v) => apic.events.insert(Event { source: IrqSource::Pic, vector: v as nat }),
            None => apic.events,
        },
        pic_alone(vp.events, pic),
        lapic_of(vp) == apic.apic.ints,
        model::accepts_pic(vp) == accepts_pic(apic),
        interrupt_b(vp, pic) == interrupt(apic, pic),
        forall|e: Event| #[trigger]
            model::can_take(vp.regs, vp.activity, e) == st.can_take(
                if e.vector == 2 {
                    Injection::Nmi
                } else {
                    Injection::Interrupt { vector: 0 }
                },
            ),
    ensures
        (exists|e: Event| #[trigger]
            vp.events.contains(e) && model::can_take(vp.regs, vp.activity, e) && model::delivers(
                true,
                vp,
                e,
            )) == (nmi_pending(apic.events) && st.can_take(Injection::Nmi) || interrupt(
            apic,
            pic,
        ) is Some && st.can_take(Injection::Interrupt { vector: 0 })),
{
    let takes = st.can_take(Injection::Interrupt { vector: 0 });
    if nmi_pending(apic.events) && st.can_take(Injection::Nmi) {
        let e = choose|e: Event| #[trigger] apic.events.contains(e) && e.vector == 2;
        assert(vp.events.contains(e) && model::can_take(vp.regs, vp.activity, e) && model::delivers(
            true,
            vp,
            e,
        ));
    } else if interrupt(apic, pic) is Some && takes {
        if pic is Some && accepts_pic(apic) {
            let e = Event { source: IrqSource::Pic, vector: pic->0 as nat };
            assert(vp.events.contains(e) && model::can_take(vp.regs, vp.activity, e)
                && model::delivers(true, vp, e));
        } else {
            let x = interrupt(apic, pic)->0;
            lemma_highest(apic.apic.ints.irr);
            assert(irr(apic.events)[x as int]);
            let e = choose|e: Event| #[trigger]
                vlapic_events(apic.events).contains(e) && e.vector == x as nat;
            assert(vp.events.contains(e) && model::can_take(vp.regs, vp.activity, e)
                && model::delivers(true, vp, e));
        }
    }
    if exists|e: Event| #[trigger]
        vp.events.contains(e) && model::can_take(vp.regs, vp.activity, e) && model::delivers(
            true,
            vp,
            e,
        ) {
        let e = choose|e: Event| #[trigger]
            vp.events.contains(e) && model::can_take(vp.regs, vp.activity, e) && model::delivers(
                true,
                vp,
                e,
            );
        if e.vector == 2 {
            if !apic.events.contains(e) {
                assert(pic == Some(e.vector as u8));
            }
            assert(nmi_pending(apic.events));
        } else if e.source is Pic {
            assert(pic == Some(e.vector as u8));
        }
    }
}

/// What hv decides for a stage B VP in activity `activity`, which isn't active, as a halted VP and
/// one that waits for a SIPI aren't, from its record `rec`, the APIC side `apic` that the decision
/// read, the PIC's vector `pic` in its run page, from 16 to 255, and its VMM's window request
/// `window` (`apic::halt::spec::decision`), is hv-spec's `exit::halt_decision` of the VP's model,
/// `Record::view_b`, in that activity and with that request (T5).
pub proof fn lemma_halt_b<B: ControlBlock>(
    rec: Record<B>,
    apic: LocalView,
    activity: Activity,
    pic: Option<u8>,
    window: bool,
)
    requires
        tied_view(apic),
        apic_wf(apic.apic),
        pic matches Some(v) ==> 16 <= v,
        !(activity is Active),
    ensures
        model_halt(decision(activity, apic, waiting(rec, window), pic)) == model::halt_decision(
            Vp { activity, window, ..rec.view_b(apic, pic) },
        ),
{
    let b = rec.view_b(apic, pic);
    let vp = Vp { activity, window, ..b };
    let g = rec.block.guest();
    let w = waiting(rec, window);
    reveal(model::halt_decision);
    // The registers that the decision reads are outside the vLAPIC's names, so the model has the
    // record's view's.
    lemma_held(rec, b.events, name::PENDING_INTERRUPTION.0 as nat);
    lemma_held(rec, b.events, name::PENDING_EVENT0.0 as nat);
    lemma_held(rec, b.events, name::INTERRUPT_STATE.0 as nat);
    lemma_held(rec, b.events, name::RFLAGS.0 as nat);
    lemma_held(rec, b.events, name::PENDING_DEBUG_EXCEPTION.0 as nat);
    lemma_held(rec, b.events, name::DR7.0 as nat);
    lemma_view_b_regs(rec, apic, pic, name::PENDING_INTERRUPTION.0 as nat);
    lemma_view_b_regs(rec, apic, pic, name::PENDING_EVENT0.0 as nat);
    lemma_view_b_regs(rec, apic, pic, name::INTERRUPT_STATE.0 as nat);
    lemma_view_b_regs(rec, apic, pic, name::RFLAGS.0 as nat);
    lemma_view_b_regs(rec, apic, pic, name::PENDING_DEBUG_EXCEPTION.0 as nat);
    lemma_view_b_regs(rec, apic, pic, name::DR7.0 as nat);
    lemma_blocking_held(rec, b.events);
    assert(blocking(vp.regs) == blocking(rec.view(b.events).regs));
    lemma_blocking_fields(vp.regs);
    lemma_redo_fields(rec.redo);
    lemma_debug(g.reg(Reg::PendingDebug), g.reg(Reg::Dr7));
    let e0 = rec.event0;
    lemma2_to64();
    assert((e0 % 2 == 1) == (e0 & 1 == 1)) by (bit_vector);
    // The model's events are the side's and the PIC's, which is no latched INIT or SIPI: the model
    // has a latch exactly when the side does, and puts it first, as hv does.
    lemma_view_b(rec, apic, pic);
    if latched(apic.events) {
        let e = choose|e: Event| #[trigger]
            apic.events.contains(e) && (model::is_init(e) || model::is_sipi(e));
        assert(vp.events.contains(e));
        return;
    }
    assert forall|e: Event| #[trigger] vp.events.contains(e) implies !model::is_init(e)
        && !model::is_sipi(e) by {
        if !apic.events.contains(e) {
            assert(e.vector == pic->0 as nat);
        }
    }
    assert forall|e: Event| #[trigger]
        model::can_take(vp.regs, vp.activity, e) == (vp.activity is Halted && w.state.can_take(
            if e.vector == 2 {
                Injection::Nmi
            } else {
                Injection::Interrupt { vector: 0 }
            },
        )) by {
        lemma_can_take(vp.regs, vp.activity, e);
    }
    if activity is Halted {
        assert(lapic_of(vp) == lapic_of(b));
        assert(model::accepts_pic(vp) == model::accepts_pic(b));
        assert(interrupt_b(vp, pic) == interrupt_b(b, pic));
        lemma_event_wakes(vp, apic, pic, w.state);
        // Each decision is the model's, one at a time.
        let h = model_halt(decision(activity, apic, w, pic));
        if h is Wake {
            assert(model::halt_decision(vp) is Wake);
        } else if h is Window {
            assert(model::halt_decision(vp) is Window);
        } else {
            assert(!model::wakes(vp));
            assert(!model::window_opens(vp));
            assert(model::halt_decision(vp) is Sleep);
        }
    } else {
        assert(!model::window_opens(vp));
        assert(model::halt_decision(vp) is Sleep);
    }
}

/// A decision that hv made for a stage B VP that isn't active as `apic::halt::spec::decision`
/// decides, from what `decided` names, is hv-spec's for the VP's model (T5, `child::Decided::ok`),
/// as `lemma_halt_b` says.
pub proof fn lemma_decided<B: ControlBlock>(decided: Decided<B>)
    requires
        tied_view(decided.apic),
        apic_wf(decided.apic.apic),
        decided.pic matches Some(v) ==> 16 <= v,
        !(decided.activity is Active),
        decided.decision == decision(
            decided.activity,
            decided.apic,
            waiting(decided.rec, decided.window),
            decided.pic,
        ),
    ensures
        decided.ok(),
{
    reveal(Decided::ok);
    lemma_halt_b(decided.rec, decided.apic, decided.activity, decided.pic, decided.window);
}

} // verus!
