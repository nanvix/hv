// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_hwspec::lapic::access::{Apic, lvt_index};
use hv_hwspec::lapic::local::{Pin, error_allows, lint_allows, pin_lvt};
use hv_hwspec::msr::apic_mode;
use hv_spec::abi::apic::{apic_of, base, irr, nmi_pending, pending, vlapic_events};
use hv_spec::env::{fixed_receipt, received};
use hv_spec::exit::{INIT_SIGNAL, NMI_VECTOR, is_init, is_sipi};
use hv_spec::hypercall::interrupt::lint_receipt;
use hv_spec::prim::{RegId, VpRef};
use hv_spec::state::{Event, IrqSource, Receipt, Vp};
use hv_vlapic::local::spec::{pin_fixed, pin_received, pulse_allows, view_signal};
use hv_vlapic::local::{PinReceipt, Signal};

use super::spec::*;
use crate::apic::history::LocalView;
use crate::apic::proofs::*;
use crate::apic::regs::spec::{reads_side, side_name, side_regs, tpr_class};
use crate::apic::send::{
    proofs as send,
    spec::{arrival, fixed_allows},
};
use crate::apic::{Local, from_child, latch, lemma_sourced, sourced, tied, view_of};

verus! {

pub(super) proof fn lemma_fixed(b: Local, a: Local, vp: VpRef, pin: Pin, vector: u8)
    requires
        tied(b),
        sourced(b.events@, vp.partition),
        pulse_allows(
            b.vlapic@.1,
            apic_mode(b.vlapic@.0),
            pin,
            a.vlapic@.1,
            PinReceipt::Fixed(vector),
        ),
        a.count@ == b.count@ && a.rate == b.rate,
        a.events@ == events(b.events@, vp, a.vlapic@.1, PinReceipt::Fixed(vector)),
        a.init == b.init,
        a.sipi == b.sipi,
        a.nmi == b.nmi,
    ensures
        tied(a),
        sourced(a.events@, vp.partition),
{
    let (pre, post, mode) = (b.vlapic@.1, a.vlapic@.1, apic_mode(b.vlapic@.0));
    let mid = choose|mid: Apic|
        #![trigger error_allows(pre.ints.errors, mid, post)]
        pin_received(pre, mode, pin, mid, PinReceipt::Fixed(vector)) && error_allows(
            pre.ints.errors,
            mid,
            post,
        );
    let level = pin_fixed(pre, mode, pin)->Some_0.1;
    assert(fixed_allows(b.vlapic@.0, pre, vector, level, post));
    lemma_tied_view(b);
    send::lemma_fixed_tied(
        view_of(Some(b))->Some_0,
        view_of(Some(a))->Some_0,
        vp,
        IrqSource::Vmm,
        vector,
        level,
        true,
    );
    lemma_arrival_latches(b.events@, IrqSource::Vmm, vector, true, post, vp);
    lemma_tied_kept(b, a);
    lemma_arrival_sourced(b.events@, IrqSource::Vmm, vector, true, post, vp);
}

pub(super) proof fn lemma_nmi(b: Local, a: Local, vp: VpRef)
    requires
        tied(b),
        sourced(b.events@, vp.partition),
        a.vlapic@ == b.vlapic@,
        a.count@ == b.count@ && a.rate == b.rate,
        a.activity == b.activity,
        a.init == b.init,
        a.sipi == b.sipi,
        a.nmi,
        a.events@ == b.events@.insert(vmm(NMI_VECTOR)),
    ensures
        tied(a),
        sourced(a.events@, vp.partition),
{
    lemma_tied_view(b);
    send::lemma_nmi_tied(view_of(Some(b))->Some_0, IrqSource::Vmm);
    lemma_vector_latches(b.events@, vmm(NMI_VECTOR));
    lemma_tied_kept(b, a);
    lemma_inserted_sourced(b.events@, vmm(NMI_VECTOR), vp.partition);
}

/// INIT discards older SIPIs but keeps an already-latched INIT's source and every x86 event.
pub(super) proof fn lemma_init(b: Local, a: Local, vp: VpRef)
    requires
        tied(b),
        sourced(b.events@, vp.partition),
        a.vlapic@ == b.vlapic@,
        a.count@ == b.count@ && a.rate == b.rate,
        a.init,
        a.sipi is None,
        a.nmi == b.nmi,
        a.events@ == events(b.events@, vp, a.vlapic@.1, PinReceipt::Signal(Signal::Init)),
    ensures
        tied(a),
        sourced(a.events@, vp.partition),
{
    let (old, new) = (b.events@, a.events@);
    let kept = old.filter(|e: Event| !is_sipi(e));
    if exists|e: Event| #[trigger] kept.contains(e) && is_init(e) {
        assert(new == kept);
    } else {
        assert(new.contains(vmm(INIT_SIGNAL)));
    }
    assert forall|e: Event| #[trigger] new.contains(e) implies !(e.source is Pic) && (e.vector < 256
        || latch(e, true, None)) by {
        if old.contains(e) {
            assert(e.vector < 256 || latch(e, b.init, b.sipi));
        }
    }
    assert forall|v: int| 0 <= v < 256 implies #[trigger] irr(new)[v] == irr(old)[v] by {
        if 16 <= v && pending(vlapic_events(old), v as nat) {
            let e = choose|e: Event| #[trigger] vlapic_events(old).contains(e) && e.vector == v;
            assert(vlapic_events(new).contains(e));
        }
        if 16 <= v && pending(vlapic_events(new), v as nat) {
            let e = choose|e: Event| #[trigger] vlapic_events(new).contains(e) && e.vector == v;
            assert(vlapic_events(old).contains(e));
        }
    }
    assert(irr(new) =~= irr(old));
    if nmi_pending(old) {
        let e = choose|e: Event| #[trigger] old.contains(e) && e.vector == 2;
        assert(new.contains(e));
    }
    if nmi_pending(new) {
        let e = choose|e: Event| #[trigger] new.contains(e) && e.vector == 2;
        assert(old.contains(e));
    }
    assert forall|e: Event| #[trigger] new.contains(e) implies old.contains(e) || from_child(
        e,
        vp.partition,
    ) by {}
    lemma_sourced(old, new, vp.partition);
}

/// The same pin result applies to the complete VP's events. Its run-page PIC event is never
/// an IRR arrival, an error interrupt, or an INIT/SIPI latch, even on a vector collision.
pub(crate) proof fn lemma_pic_events(before: Set<Event>, vp: VpRef, post: Apic, r: PinReceipt)
    requires
        forall|e: Event| #[trigger] before.contains(e) && e.source is Pic ==> e.vector < 256,
    ensures
        ({
            let after = events(before, vp, post, r);
            let pic = before.filter(|e: Event| e.source is Pic);
            &&& after == events(vlapic_events(before), vp, post, r).union(pic)
            &&& after.filter(|e: Event| e.source is Pic) == pic
        }),
{
    let side = vlapic_events(before);
    let pic = before.filter(|e: Event| e.source is Pic);
    let after = events(before, vp, post, r);
    match r {
        PinReceipt::Fixed(v) => {
            let arrived = arrival(before, IrqSource::Vmm, v, true);
            assert(vlapic_events(arrived) =~= arrival(side, IrqSource::Vmm, v, true));
            assert(arrived.filter(|e: Event| e.source is Pic) =~= pic);
            send::lemma_written_with_pic(arrived, post, vp);
        },
        PinReceipt::Signal(Signal::Init) => {
            let kept = before.filter(|e: Event| !is_sipi(e));
            let local = side.filter(|e: Event| !is_sipi(e));
            assert(kept =~= local.union(pic));
            assert((exists|e: Event| #[trigger] kept.contains(e) && is_init(e)) == (exists|e: Event|
             #[trigger]
                local.contains(e) && is_init(e))) by {
                if exists|e: Event| #[trigger] kept.contains(e) && is_init(e) {
                    let e = choose|e: Event| #[trigger] kept.contains(e) && is_init(e);
                    assert(local.contains(e));
                }
                if exists|e: Event| #[trigger] local.contains(e) && is_init(e) {
                    let e = choose|e: Event| #[trigger] local.contains(e) && is_init(e);
                    assert(kept.contains(e));
                }
            }
        },
        _ => {},
    }
    assert(after =~= events(side, vp, post, r).union(pic));
    assert(after.filter(|e: Event| e.source is Pic) =~= pic) by {
        broadcast use vstd::set::Set::lemma_map_by_contains;

    }
}

/// The receiver's actual result supplies hv-spec's receipt. Apply its event change to the VP's
/// own events: those of the claimed side in setup, or those including the PIC after finalization.
pub proof fn lemma_model(x: Vp, vp: VpRef, b: LocalView, a: LocalView, pin: Pin, r: PinReceipt)
    requires
        pulsed(b, a, vp, pin, r),
        apic_of(x) == b.apic,
        base(x.regs) == b.base,
    ensures
        ({
            let t = outcome(b.apic, pin, a.apic, r);
            &&& lint_receipt(x, pin, t.0, t.1)
            &&& received(x, vp, vmm(t.0), t.1).events == events(x.events, vp, a.apic, r)
            &&& t.1 is Dropped ==> a == b
        }),
{
    let (pre, post, mode) = (b.apic, a.apic, apic_mode(b.base));
    let mid = choose|mid: Apic|
        #![trigger error_allows(pre.ints.errors, mid, post)]
        pin_received(pre, mode, pin, mid, r) && error_allows(pre.ints.errors, mid, post);
    reveal(lint_receipt);
    reveal(fixed_receipt);
    let t = outcome(pre, pin, post, r);
    if let Some((vector, level)) = pin_fixed(pre, mode, pin) {
        let entry = pre.lvt[lvt_index(pin_lvt(pin))];
        assert((entry & 0xff) < 256) by (bit_vector);
        assert(t.0 == (entry & 0xff) as nat);
        assert(fixed_receipt(x, vector, level, t.1));
    }
    assert(lint_allows(
        apic_of(x),
        hv_spec::abi::apic::mode(x.regs),
        pin,
        mid,
        view_signal(r.direct()),
    ));
}

/// A setup VP can omit registers that still have their power-up values. A fixed pin receipt
/// writes the APIC registers; a direct signal or drop keeps even that sparse representation.
pub(crate) proof fn lemma_setup(
    x: Vp,
    vp: VpRef,
    first: Local,
    last: Local,
    pin: Pin,
    r: PinReceipt,
) -> (t: (nat, Receipt))
    requires
        tied(first),
        ({
            let b = view_of(Some(first))->Some_0;
            &&& reads_side(x.regs, b)
            &&& x.events == b.events && x.activity == b.activity
            &&& pulsed(b, view_of(Some(last))->Some_0, vp, pin, r)
        }),
    ensures
        ({
            let b = view_of(Some(first))->Some_0;
            let a = view_of(Some(last))->Some_0;
            let after = received(x, vp, vmm(t.0), t.1);
            &&& t == outcome(b.apic, pin, a.apic, r)
            &&& lint_receipt(x, pin, t.0, t.1)
            &&& reads_side(after.regs, a)
            &&& after.events == a.events && after.activity == a.activity
            &&& tpr_class(after.regs) == tpr_class(x.regs)
            &&& forall|id: RegId|
                #![trigger after.regs.contains_key(id)]
                #![trigger x.regs.contains_key(id)]
                !side_name(id) ==> after.regs.contains_key(id) == x.regs.contains_key(id) && (
                x.regs.contains_key(id) ==> after.regs[id] == x.regs[id])
        }),
{
    broadcast use vstd::set_lib::range_set_properties;

    let b = view_of(Some(first))->Some_0;
    let a = view_of(Some(last))->Some_0;
    first.vlapic.lemma_wf();
    first.vlapic.lemma_ids();
    crate::apic::state::model::lemma_apic_of(x, b);
    lemma_model(x, vp, b, a, pin, r);
    let t = outcome(b.apic, pin, a.apic, r);
    if r is Fixed {
        let mid = choose|mid: Apic|
            #![trigger error_allows(b.apic.ints.errors, mid, a.apic)]
            pin_received(b.apic, apic_mode(b.base), pin, mid, r) && error_allows(
                b.apic.ints.errors,
                mid,
                a.apic,
            );
        assert(a.apic.x2apic_id == b.apic.x2apic_id && a.apic.ints.tpr == b.apic.ints.tpr);
        let after = received(x, vp, vmm(t.0), t.1);
        assert(after.regs =~= side_regs(x.regs, a));
        crate::apic::regs::fold::lemma_side_regs(x.regs, a);
        crate::apic::state::model::lemma_holds_reads(after.regs, a);
        crate::apic::regs::setup::lemma_reads_class(x.regs, b);
        crate::apic::regs::setup::lemma_reads_class(after.regs, a);
    }
    t
}

} // verus!
