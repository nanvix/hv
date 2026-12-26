// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's plan hold's last write, its take of what the entry injects, is hv-spec's
//! `Step::Inject` on the VP's model (`Record::view_b`), or a stutter (`lemma_inject_b`). From a
//! state whose VP the model holds with the APIC side that the plan read (`super::side::models`),
//! hv-virt's `lemma_plan_injects_first_b` gives the event that the plan injects fresh, and its
//! injection (hv-spec's `exit::inject`, hv-virt's `after_inject`) leaves the VP as the model holds
//! it with the side that the hold wrote, as far as the vLAPIC goes (`super::side::models_apic`):
//! the vLAPIC's registers, with the ISR that the injection of the vLAPIC's vector sets, the pending
//! events and the activity. Its other registers are hv-spec's `exit::injected`'s: the event queued
//! as the pending interruption, as a record holds it as its delivery to redo (`lemma_queued`). An
//! injection of the PIC's interrupt, the run page's vector with the vLAPIC accepting the PIC's
//! interrupts, leaves the side as it is, and the model takes the PIC's event at the hold, so the
//! model's VP has no PIC vector from then on: the run carries it (`child::Pic::carried`). A plan
//! that injects nothing fresh, a redelivery's included, leaves the side as it is, a stutter.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::access::Apic;
use hv_hwspec::lapic::mode::apic_wf;
use hv_hwspec::lapic::{dispatch, pending};
use hv_spec::abi::apic::{isr_regs, lapic_of, nmi_pending, vlapic_names, with_vlapic_regs};
use hv_spec::exit::{self as model, inject, injected, interruption_of};
use hv_spec::prim::{CpuId, Regs};
use hv_spec::state::{Event, IrqSource, State, Vp};
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::event::proofs::lemma_plan_injects_first_b;
use hv_virt::event::spec::{after_inject, delivers, interrupt_b, pic_alone};

use super::side::{models, models_apic};
use super::{lemma_events_b, lemma_ints_b, lemma_lint0_b};
use crate::apic::history::LocalView;
use crate::apic::plan::proofs::lemma_vector_taken;
use crate::apic::plan::spec::{accepts_pic, fresh, interrupt, tied_view};
use crate::apic::regs::spec::side_regs;
use crate::child::PlannedB;
use crate::record::Record;
use crate::vps::regs::Loc;
use crate::vps::regs::proofs::{lemma_loc, lemma_loc_injective, lemma_origin_pic};
use crate::vps::regs::spec::{event_bits, held, interruption, loc, names, value};

verus! {

/// The pending-interruption value of a delivery to redo, an NMI or an external interrupt that
/// delivers event `e` (`vps::regs::spec::interruption`), is the one that queues `e` (hv-spec's
/// `exit::interruption_of`).
proof fn lemma_interruption_of(i: Injection, e: Event)
    requires
        delivers(i, e),
        (i is Nmi) == (e.vector == 2),
    ensures
        interruption(Some(i)) as int == interruption_of(e),
{
    if let Injection::Interrupt { vector } = i {
        let b = event_bits(0, vector, 0);
        assert(b == 1u64 + 0x1_0000u64 * (vector as u64)) by (bit_vector)
            requires
                b == 1u64 | (0u64 << 1u64) | (((0u8 & 0xf) as u64) << 5u64) | ((vector as u64)
                    << 16u64),
        ;
    } else {
        assert(event_bits(2, 2, 0) == 0x2_0005) by (compute_only);
    }
}

/// A VP's record with no delivery to redo, once a run that ends before its entry keeps the NMI or
/// external interrupt `i` that delivers event `e` as its delivery to redo, marked the PIC's exactly
/// for the PIC's event (`child::Late`), holds the registers that hv-spec's `exit::injected` leaves
/// of the ones that it held: `e` queued as the pending interruption, with its PIC origin
/// (`vps::regs::spec::origin`), which only a stage B VP's record holds the PIC's.
pub proof fn lemma_queued<B: ControlBlock>(rec: Record<B>, features: u64, i: Injection, e: Event)
    requires
        rec.apic || !(e.source is Pic),
        rec.redo is None,
        delivers(i, e),
        (i is Nmi) == (e.vector == 2),
        e.source is Pic ==> e.vector >= 16,
    ensures
        held(Record { redo: Some(i), redo_pic: e.source is Pic, ..rec }, features) == injected(
            held(rec, features),
            e,
        ),
{
    reveal(injected);
    let new = Record { redo: Some(i), redo_pic: e.source is Pic, ..rec };
    let pi = name::PENDING_INTERRUPTION.0 as nat;
    lemma_interruption_of(i, e);
    lemma_origin_pic(rec);
    lemma_origin_pic(new);
    lemma_loc(pi);
    assert(names().contains(pi));
    assert forall|n: nat| n != pi implies #[trigger] value(new, n) == value(rec, n) by {
        lemma_loc(n);
        if loc(n) == Loc::Pending {
            lemma_loc_injective(n, pi);
        }
    }
    assert(held(new, features) =~= injected(held(rec, features), e));
}

/// What a change of a VP's other registers keeps of its vLAPIC's (hv-spec's
/// `abi::apic::with_vlapic_regs`): the vLAPIC's names as `before` holds them, and the other names
/// as `regs` holds them.
proof fn lemma_kept(regs: Regs, before: Regs)
    ensures
        with_vlapic_regs(regs, before).restrict(vlapic_names()) == before.restrict(vlapic_names()),
        with_vlapic_regs(regs, before).remove_keys(vlapic_names()) == regs.remove_keys(
            vlapic_names(),
        ),
{
    let (n, kept) = (vlapic_names(), with_vlapic_regs(regs, before));
    assert(kept.restrict(n) =~= before.restrict(n));
    assert(kept.remove_keys(n) =~= regs.remove_keys(n));
}

/// `lemma_kept`, with the ISR's words `isr` written over, as the injection of the vLAPIC's vector
/// writes them (hv-spec's `exit::taken_regs`): they're names of the vLAPIC's, so the other names
/// stay `regs`'s.
proof fn lemma_kept_isr(regs: Regs, before: Regs, isr: Seq<bool>)
    ensures
        with_vlapic_regs(regs, before).union_prefer_right(isr_regs(isr)).restrict(vlapic_names())
            == before.union_prefer_right(isr_regs(isr)).restrict(vlapic_names()),
        with_vlapic_regs(regs, before).union_prefer_right(isr_regs(isr)).remove_keys(vlapic_names())
            == regs.remove_keys(vlapic_names()),
{
    broadcast use vstd::set_lib::range_set_properties;

    let (n, w) = (vlapic_names(), with_vlapic_regs(regs, before).union_prefer_right(isr_regs(isr)));
    assert(w.restrict(n) =~= before.union_prefer_right(isr_regs(isr)).restrict(n));
    assert(w.remove_keys(n) =~= regs.remove_keys(n));
}

/// The model's registers with APIC side `l` once its vLAPIC dispatches `vector` (hv-hwspec's
/// `lapic::dispatch`) are those with `l`, with the ISR's words that the dispatch leaves written
/// over them: the dispatch changes only the IRR, which the pending events hold, and the ISR.
proof fn lemma_dispatched(regs: Regs, l: LocalView, vector: u8)
    ensures
        side_regs(
            regs,
            LocalView { apic: Apic { ints: dispatch(l.apic.ints, vector), ..l.apic }, ..l },
        ) == side_regs(regs, l).union_prefer_right(isr_regs(dispatch(l.apic.ints, vector).isr)),
{
    broadcast use vstd::set_lib::range_set_properties;

    let m = LocalView { apic: Apic { ints: dispatch(l.apic.ints, vector), ..l.apic }, ..l };
    assert(side_regs(regs, m) =~= side_regs(regs, l).union_prefer_right(
        isr_regs(dispatch(l.apic.ints, vector).isr),
    ));
}

/// `super::lemma_view_b` for a VP `x` that the model holds with tied APIC side `l` and the PIC's
/// vector `pic` (`models`), whatever its run state and window request: the plan's inputs that
/// hv-virt's `lemma_plan_injects_first_b` reads of `x` are the side's.
proof fn lemma_models_b<B: ControlBlock>(x: Vp, rec: Record<B>, l: LocalView, pic: Option<u8>)
    requires
        models(x, rec, l, pic),
        tied_view(l),
        apic_wf(l.apic),
        pic != Some(2u8),
    ensures
        pic_alone(x.events, pic),
        nmi_pending(x.events) == nmi_pending(l.events),
        lapic_of(x) == l.apic.ints,
        model::accepts_pic(x) == accepts_pic(l),
        interrupt_b(x, pic) == interrupt(l, pic),
{
    let regs = rec.view(x.events).regs;
    lemma_events_b(l, pic, x.events);
    lemma_ints_b(x, regs, l);
    lemma_lint0_b(x, regs, l);
}

/// A stage B VP's plan hold's take, from a state `s` whose VP on CPU `cpu` the model holds with
/// the APIC side that the plan read (`models`), as `planned` says (`child::PlannedB::ok`), is
/// hv-spec's `Step::Inject` of the event `e` that the plan injects fresh, if any, and a stutter
/// otherwise. The injection leaves the VP as the model holds it with the side that the hold wrote,
/// as far as the vLAPIC goes (`models_apic`), with no PIC vector left if it injected the PIC's
/// (`from`), and with the registers outside the vLAPIC's names that hv-spec's `exit::injected`
/// gives. The PIC's event is the one injected exactly when the plan injects the PIC's interrupt
/// (`from`): the run page's vector, with the vLAPIC accepting the PIC's interrupts.
pub proof fn lemma_inject_b<B: ControlBlock>(s: State, cpu: CpuId, planned: PlannedB<B>) -> (e:
    Event)
    requires
        planned.ok(),
        s.cpus.contains_key(cpu),
        s.partitions[s.running(cpu).partition].apic,
        models(s.vp(s.running(cpu)), planned.rec, planned.before, planned.pic),
    ensures
        ({
            let v = s.running(cpu);
            let left = if planned.from {
                None
            } else {
                planned.pic
            };
            match fresh(planned.redo, planned.plan.inject) {
                Some(i) => {
                    &&& s.vp(v).events.contains(e)
                    &&& delivers(i, e)
                    &&& (e.source is Pic) == planned.from
                    &&& inject(s, after_inject(s, cpu, e), cpu, e)
                    &&& models_apic(after_inject(s, cpu, e).vp(v), planned.rec, planned.after, left)
                    &&& after_inject(s, cpu, e).vp(v).regs.remove_keys(vlapic_names()) == injected(
                        s.vp(v).regs,
                        e,
                    ).remove_keys(vlapic_names())
                },
                None => planned.after == planned.before && !planned.from,
            }
        }),
{
    let v = s.running(cpu);
    let x = s.vp(v);
    let (rec, before, after, pic) = (planned.rec, planned.before, planned.after, planned.pic);
    lemma_models_b(x, rec, before, pic);
    let e = lemma_plan_injects_first_b(s, cpu, pic, planned.state, planned.debug);
    if let Some(i) = fresh(planned.redo, planned.plan.inject) {
        let z = after_inject(s, cpu, e).vp(v);
        let r = rec.view(before.events).regs;
        assert(x.regs == side_regs(r, before));
        match i {
            Injection::Nmi => {
                lemma_kept(injected(x.regs, e), x.regs);
                assert(rec.view_b(after, pic).regs == x.regs);
                assert(z.events =~= rec.view_b(after, pic).events);
            },
            Injection::Interrupt { vector } => {
                if planned.from {
                    let p = Event { source: IrqSource::Pic, vector: vector as nat };
                    assert(x.events.contains(p));
                    if !(e.source is Pic) {
                        // The PIC's event outranks the vLAPIC's of its vector, so `first` doesn't
                        // put that one first.
                        assert(model::can_take(x.regs, x.activity, p));
                        assert(model::delivers(true, x, p));
                        assert(model::outranks(p, e));
                    }
                    assert(e == p);
                    lemma_kept(injected(x.regs, e), x.regs);
                    assert(rec.view_b(after, None).regs == x.regs);
                    assert(z.events =~= rec.view_b(after, None).events);
                } else {
                    assert(!(e.source is Pic));
                    assert(pending(before.apic.ints) == Some(vector));
                    lemma_vector_taken(before, vector);
                    let d = dispatch(before.apic.ints, vector);
                    lemma_kept_isr(injected(x.regs, e), x.regs, d.isr);
                    lemma_dispatched(r, before, vector);
                    assert(rec.view_b(after, pic).regs == x.regs.union_prefer_right(
                        isr_regs(d.isr),
                    ));
                    assert(z.events =~= rec.view_b(after, pic).events);
                }
            },
            // With nothing to redo, hv-virt's `chosen` picks only an NMI or an interrupt.
            _ => {},
        }
    }
    e
}

} // verus!
