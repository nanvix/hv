// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::apic::{APIC_CLOCK_RATE, apic_names, irr, vlapic_events, written_regs};
use hv_spec::abi::reg;
use hv_spec::env::received;
use hv_spec::prim::{Regs, VpRef};
use hv_spec::state::{Event, IrqSource, Receipt, Vp};
use vstd::prelude::*;

use super::spec::{agrees, applied, at, modeled, nmi, step};
use crate::apic::Activity;
use crate::apic::history::{LocalView, grown, proofs::lemma_pends_grown};
use crate::apic::plan::spec::tied_view;
use crate::apic::regs::fold::lemma_side_regs;
use crate::apic::regs::spec::side_regs;
use crate::apic::send::proofs::lemma_owned_fixed;
use crate::apic::send::spec::owned_fixed;
use crate::apic::send::{Pend, Sender};
use crate::apic::state::model::{lemma_apic_of, lemma_holds_reads, vlapic_wf};

verus! {

/// A VP of the model with APIC side `b` in place of its own (`at`) has `b` as hv-spec reads it
/// (`agrees`), if `b` is tied, with a vLAPIC as hv-vlapic's always is.
pub(in crate::directory) proof fn lemma_agrees(v: Vp, b: LocalView)
    requires
        tied_view(b),
        vlapic_wf(b.apic),
    ensures
        agrees(at(v, b), b),
{
    let x = at(v, b);
    lemma_side_regs(v.regs, b);
    lemma_holds_reads(x.regs, b);
    assert(vlapic_events(x.events) =~= b.events);
    assert(vlapic_events(b.events) =~= b.events);
    assert(irr(x.events) =~= irr(b.events));
    lemma_apic_of(x, b);
}

/// The registers that hv-spec writes back for APIC side `a` (`written_regs`) are `a`'s in place of
/// the APIC's names (`side_regs`), over registers that hold the x2APIC ID and the clock's rate of
/// `a`, which no write changes.
pub(in crate::directory) proof fn lemma_written_side(regs: Regs, a: LocalView)
    requires
        regs.contains_key(reg(name::INITIAL_APIC_ID)),
        regs[reg(name::INITIAL_APIC_ID)] == a.apic.x2apic_id as int,
        regs.contains_key(APIC_CLOCK_RATE),
        regs[APIC_CLOCK_RATE] == a.rate as int,
    ensures
        written_regs(regs, a.apic, a.base, a.deadline, a.count) == side_regs(regs, a),
{
    broadcast use vstd::set_lib::range_set_properties;

    assert(!apic_names().contains(reg(name::INITIAL_APIC_ID)));
    assert(!apic_names().contains(APIC_CLOCK_RATE));
    assert(written_regs(regs, a.apic, a.base, a.deadline, a.count) =~= side_regs(regs, a));
}

pub(super) proof fn lemma_applied(vp: VpRef, vector: u8, b: LocalView, a: LocalView, t: Receipt)
    requires
        tied_view(b),
        vlapic_wf(b.apic),
        a.apic.x2apic_id == b.apic.x2apic_id,
        a.rate == b.rate,
        t is Dropped ==> a == b,
        if vector == 2 {
            t is Pend && nmi(vp, b, a)
        } else {
            modeled(vp, vector, b, a, t)
        },
    ensures
        forall|v: Vp| #[trigger] applied(v, vp, vector, b, a, t),
{
    broadcast use vstd::set_lib::range_set_properties;

    assert forall|v: Vp| #[trigger] applied(v, vp, vector, b, a, t) by {
        let x = at(v, b);
        lemma_agrees(v, b);
        assert(x.events.filter(|e: Event| e.source is Pic) =~= v.events.filter(
            |e: Event| e.source is Pic,
        ));
        if vector != 2 && !(t is Dropped) {
            assert(step(x, vp, vector, a, t));
            assert(!apic_names().contains(reg(name::INITIAL_APIC_ID)));
            assert(written_regs(x.regs, a.apic, a.base, a.deadline, a.count) =~= side_regs(
                v.regs,
                a,
            ));
        }
    }
}

pub(super) proof fn lemma_fixed(
    vp: VpRef,
    vector: u8,
    b: LocalView,
    a: LocalView,
    took: Option<Activity>,
) -> (t: Receipt)
    requires
        vector >= 16,
        owned_fixed(b, a, vp, Sender::Vmm, vector, false, took),
    ensures
        (t is Dropped) == (took is None),
        grown(Some(b), Some(a)),
        modeled(vp, vector, b, a, t),
{
    if took is Some {
        lemma_pends_grown(b, a, vp, IrqSource::Vmm, Pend::Fixed { vector, level: false });
    }
    let t = if took is Some {
        Receipt::Fixed { apic: a.apic }
    } else {
        Receipt::Dropped
    };
    assert forall|x: Vp| #[trigger] agrees(x, b) implies step(x, vp, vector, a, t) by {
        // The shared lemma also reports activity. Only its APIC receipt and event update
        // matter for an addressed assertion; neither depends on the VP's activity.
        lemma_owned_fixed(Vp { activity: b.activity, ..x }, vp, b, a, vector, false, took);
        reveal(hv_spec::env::fixed_receipt);
    }
    t
}

pub(super) proof fn lemma_nmi(vp: VpRef, b: LocalView, a: LocalView)
    requires
        a == (LocalView {
            events: b.events.insert(Event { source: IrqSource::Vmm, vector: 2 }),
            ..b
        }),
    ensures
        grown(Some(b), Some(a)),
        nmi(vp, b, a),
{
    let e = Event { source: IrqSource::Vmm, vector: 2 };
    assert forall|x: Vp| vlapic_events(x.events) == b.events implies #[trigger] received(
        x,
        vp,
        e,
        Receipt::Pend,
    ) == (Vp { events: a.events.union(x.events.filter(|f: Event| f.source is Pic)), ..x }) by {
        assert(x.events.insert(e) =~= a.events.union(x.events.filter(|f: Event| f.source is Pic)));
    }
}

} // verus!
