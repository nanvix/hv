// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv plans a stage B VP's entry from agrees with hv-spec's model of the VP
//! (`Record::view_b`): the record's blocking, and the APIC side that the plan read
//! (`apic::plan::plan_take`), with the PIC's vector in the VP's run page. They give hv-virt's
//! `lemma_plan_injects_first_b` its premises (T5), and two VPs whose models are the same plan the
//! same entry (T6). The submodules map a stage B VP's holds to hv-spec's steps on that model, one
//! module per step: the model's APIC (`side`), the timer's expiry (`expire`), the plan's take
//! (`inject`), a run that ends before its entry (`early`), the VP's accesses to its vLAPIC
//! (`access`), the take-backs of the deliveries that an exit's handling displaces (`untake`), the
//! completion of its HLT (`hlt`), and the HLT's halt, which hv decides on (`halted`). DispatchVp's
//! checks of the VP don't depend on its vLAPIC, so its timer's expiry can't change them (`valid`),
//! and the PIC's vector that hv keeps for the VP stands for the model's one PIC event (`pic`).

pub mod access;
pub mod early;
pub mod expire;
pub mod halted;
pub mod hlt;
pub mod inject;
pub mod pic;
pub mod side;
pub mod untake;
pub mod valid;

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::Lapic;
use hv_hwspec::lapic::mode::apic_wf;
use hv_spec::abi::apic::proofs::lemma_word;
use hv_spec::abi::apic::{
    APIC_ISR0, APIC_LVT_TIMER, APIC_TMR0, apic_names, apic_of, irr, lapic_of, nmi_pending,
    vlapic_events, vlapic_names, written_regs,
};
use hv_spec::abi::{reg, reg_value};
use hv_spec::exit as model;
use hv_spec::prim::Regs;
use hv_spec::state::{Event, IrqSource, Vp};
use hv_virt::block::ControlBlock;
use hv_virt::event::spec::{agrees, debug_pending, interrupt_b, pic_alone};

use super::alike::{blocking, debug_of, lemma_blocking_held, lemma_plan_inputs, redo_wf};
use super::inject::lemma_blocking_agrees;
use super::view::lemma_held;
use crate::apic::history::LocalView;
use crate::apic::plan::spec::{accepts_pic, interrupt, tied_view};
use crate::record::Record;

verus! {

/// A register name below 80000H names none of the vLAPIC's registers: RFLAGS, the interrupt state,
/// the pending interruption and debug exceptions, and DR7 among them.
proof fn lemma_apart(n: nat)
    requires
        n < 0x8_0000,
    ensures
        !vlapic_names().contains(n),
{
    broadcast use vstd::set_lib::range_set_properties;

}

/// A stage B VP's model holds its record's view's registers outside the vLAPIC's names.
pub proof fn lemma_view_b_regs<B: ControlBlock>(
    rec: Record<B>,
    apic: LocalView,
    pic: Option<u8>,
    n: nat,
)
    requires
        n < 0x8_0000,
    ensures
        reg_value(rec.view_b(apic, pic).regs, n) == reg_value(
            rec.view(rec.view_b(apic, pic).events).regs,
            n,
        ),
{
    lemma_apart(n);
    assert(!apic_names().contains(n));
}

/// What blocks a stage B VP's events, as its record holds it, agrees with hv-spec's `can_take` of
/// the VP's model while the VP is active, as it is whenever hv plans its entry: the vLAPIC leaves
/// RFLAGS and the interrupt state as the record's view has them.
pub proof fn lemma_record_agrees_b<B: ControlBlock>(
    rec: Record<B>,
    apic: LocalView,
    pic: Option<u8>,
)
    requires
        apic.activity is Active,
    ensures
        agrees(
            rec.block.guest().interruptibility(),
            rec.view_b(apic, pic).regs,
            rec.view_b(apic, pic).activity,
        ),
{
    let b = rec.view_b(apic, pic);
    let v = rec.view(b.events);
    lemma_blocking_held(rec, b.events);
    lemma_held(rec, b.events, name::RFLAGS.0 as nat);
    lemma_held(rec, b.events, name::INTERRUPT_STATE.0 as nat);
    lemma_view_b_regs(rec, apic, pic, name::RFLAGS.0 as nat);
    lemma_view_b_regs(rec, apic, pic, name::INTERRUPT_STATE.0 as nat);
    assert(blocking(b.regs) == blocking(v.regs));
    lemma_blocking_agrees(b.regs, b.activity);
}

/// The pending events of a stage B VP's model (`Record::view_b`), the APIC side's with the PIC's
/// event for `pic`: the PIC's vector stands for its event alone, and the NMI and the IRR are the
/// APIC side's.
proof fn lemma_events_b(apic: LocalView, pic: Option<u8>, events: Set<Event>)
    requires
        tied_view(apic),
        pic != Some(2u8),
        events == match pic {
            Some(v) => apic.events.insert(Event { source: IrqSource::Pic, vector: v as nat }),
            None => apic.events,
        },
    ensures
        pic_alone(events, pic),
        nmi_pending(events) == nmi_pending(apic.events),
        irr(events) == apic.apic.ints.irr,
{
    if nmi_pending(events) {
        let e = choose|e: Event| #[trigger] events.contains(e) && e.vector == 2;
        assert(apic.events.contains(e));
    }
    if nmi_pending(apic.events) {
        let e = choose|e: Event| #[trigger] apic.events.contains(e) && e.vector == 2;
        assert(events.contains(e));
    }
    assert(vlapic_events(events) =~= vlapic_events(apic.events));
}

/// The fixed-interrupt state of the vLAPIC of a stage B VP's model `vp`, whose registers
/// `Record::view_b` writes from APIC side `apic` over `regs`, is the APIC side's, but for the IRR,
/// which the VP's events give: the ISR's and the TMR's words, word by word, the TPR, the SVR and
/// the errors.
proof fn lemma_ints_b(vp: Vp, regs: Regs, apic: LocalView)
    requires
        apic_wf(apic.apic),
        vp.regs == written_regs(regs, apic.apic, apic.base, apic.deadline, apic.count).insert(
            reg(name::INITIAL_APIC_ID),
            apic.apic.x2apic_id as int,
        ),
    ensures
        lapic_of(vp) == (Lapic { irr: irr(vp.events), ..apic.apic.ints }),
{
    let (a, x) = (apic.apic, apic_of(vp));
    assert forall|v: int|
        #![trigger x.ints.isr[v]]
        #![trigger x.ints.tmr[v]]
        0 <= v < 256 implies x.ints.isr[v] == a.ints.isr[v] && x.ints.tmr[v] == a.ints.tmr[v] by {
        let n = (v / 32) as nat;
        assert(apic_names().contains(APIC_ISR0 + n) && apic_names().contains(APIC_TMR0 + n)) by {
            broadcast use vstd::set_lib::range_set_properties;

        }
        lemma_word(a.ints.isr, n, 32);
        lemma_word(a.ints.tmr, n, 32);
        assert(32 * n + v % 32 == v);
    }
    assert(x.ints.isr =~= a.ints.isr);
    assert(x.ints.tmr =~= a.ints.tmr);
}

/// A stage B VP's model `vp`, whose registers `Record::view_b` writes from APIC side `apic` over
/// `regs`, accepts the PIC's interrupts exactly when the APIC side does: it has the side's mode
/// and LINT0 entry.
proof fn lemma_lint0_b(vp: Vp, regs: Regs, apic: LocalView)
    requires
        vp.regs == written_regs(regs, apic.apic, apic.base, apic.deadline, apic.count).insert(
            reg(name::INITIAL_APIC_ID),
            apic.apic.x2apic_id as int,
        ),
    ensures
        model::accepts_pic(vp) == accepts_pic(apic),
{
    assert(apic_names().contains(APIC_LVT_TIMER + 3)) by {
        broadcast use vstd::set_lib::range_set_properties;

    }
}

/// A stage B VP's model, with a tied APIC side whose registers are well formed and the PIC's
/// vector `pic`, gives hv-virt's `lemma_plan_injects_first_b` the plan's inputs: the PIC's vector
/// stands for its PIC event, its NMI is the APIC side's, its vLAPIC's fixed interrupts are the
/// APIC side's, and so are its acceptance of the PIC's interrupts and the interrupt that hv plans.
pub proof fn lemma_view_b<B: ControlBlock>(rec: Record<B>, apic: LocalView, pic: Option<u8>)
    requires
        tied_view(apic),
        apic_wf(apic.apic),
        pic != Some(2u8),
    ensures
        ({
            let vp = rec.view_b(apic, pic);
            &&& pic_alone(vp.events, pic)
            &&& nmi_pending(vp.events) == nmi_pending(apic.events)
            &&& lapic_of(vp) == apic.apic.ints
            &&& model::accepts_pic(vp) == accepts_pic(apic)
            &&& interrupt_b(vp, pic) == interrupt(apic, pic)
        }),
{
    let vp = rec.view_b(apic, pic);
    let regs = rec.view(vp.events).regs;
    lemma_events_b(apic, pic, vp.events);
    lemma_ints_b(vp, regs, apic);
    lemma_lint0_b(vp, regs, apic);
}

/// Two stage B VPs whose models are the same (`Record::view_b`) plan the same entry (T6): the
/// same delivery to redo, blocking, and answer to whether a debug exception goes first
/// (`alike::lemma_plan_inputs`), the same PIC vector, and the same NMI and interrupt from their APIC
/// sides.
pub proof fn lemma_same_plan_b<B: ControlBlock>(
    rec1: Record<B>,
    apic1: LocalView,
    pic1: Option<u8>,
    rec2: Record<B>,
    apic2: LocalView,
    pic2: Option<u8>,
)
    requires
        redo_wf(rec1.redo),
        redo_wf(rec2.redo),
        tied_view(apic1),
        tied_view(apic2),
        apic_wf(apic1.apic),
        apic_wf(apic2.apic),
        pic1 != Some(2u8),
        pic2 != Some(2u8),
        rec1.view_b(apic1, pic1) == rec2.view_b(apic2, pic2),
    ensures
        rec1.redo == rec2.redo,
        rec1.block.guest().interruptibility() == rec2.block.guest().interruptibility(),
        debug_pending(
            rec1.block.guest().reg(hv_virt::guest::Reg::PendingDebug),
            rec1.block.guest().reg(hv_virt::guest::Reg::Dr7),
        ) == debug_pending(
            rec2.block.guest().reg(hv_virt::guest::Reg::PendingDebug),
            rec2.block.guest().reg(hv_virt::guest::Reg::Dr7),
        ),
        pic1 == pic2,
        nmi_pending(apic1.events) == nmi_pending(apic2.events),
        interrupt(apic1, pic1) == interrupt(apic2, pic2),
{
    let vp = rec1.view_b(apic1, pic1);
    lemma_view_b(rec1, apic1, pic1);
    lemma_view_b(rec2, apic2, pic2);
    if let Some(p) = pic1 {
        assert(vp.events.contains(Event { source: IrqSource::Pic, vector: p as nat }));
    }
    if let Some(p) = pic2 {
        assert(vp.events.contains(Event { source: IrqSource::Pic, vector: p as nat }));
    }
    lemma_plan_inputs(rec1, vp.events);
    lemma_plan_inputs(rec2, vp.events);
    lemma_view_b_regs(rec1, apic1, pic1, name::PENDING_INTERRUPTION.0 as nat);
    lemma_view_b_regs(rec2, apic2, pic2, name::PENDING_INTERRUPTION.0 as nat);
    lemma_view_b_regs(rec1, apic1, pic1, name::RFLAGS.0 as nat);
    lemma_view_b_regs(rec2, apic2, pic2, name::RFLAGS.0 as nat);
    lemma_view_b_regs(rec1, apic1, pic1, name::INTERRUPT_STATE.0 as nat);
    lemma_view_b_regs(rec2, apic2, pic2, name::INTERRUPT_STATE.0 as nat);
    lemma_view_b_regs(rec1, apic1, pic1, name::PENDING_DEBUG_EXCEPTION.0 as nat);
    lemma_view_b_regs(rec2, apic2, pic2, name::PENDING_DEBUG_EXCEPTION.0 as nat);
    lemma_view_b_regs(rec1, apic1, pic1, name::DR7.0 as nat);
    lemma_view_b_regs(rec2, apic2, pic2, name::DR7.0 as nat);
    assert(blocking(rec1.view(vp.events).regs) == blocking(rec2.view(vp.events).regs));
    assert(debug_of(rec1.view(vp.events).regs) == debug_of(rec2.view(vp.events).regs));
}

} // verus!
