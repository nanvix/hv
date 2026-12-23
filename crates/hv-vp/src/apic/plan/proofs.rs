// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs that `plan_take`'s writes keep a stage B VP's APIC side tied: the timer's expiry, and the
//! take of an NMI or of the vLAPIC's vector.

use vstd::prelude::*;

use hv_hwspec::lapic::access::{Apic, LVT_MASK, lvt_index};
use hv_hwspec::lapic::local::error_allows;
use hv_hwspec::lapic::proofs::lemma_highest;
use hv_hwspec::lapic::regs::Lvt;
use hv_hwspec::lapic::timer::expire_allows;
use hv_hwspec::lapic::{Lapic, dispatch, highest, pending, receive_fixed};
use hv_spec::abi::apic::{irr, nmi_pending, pending as pends, vlapic_events};
use hv_spec::exit::proofs::lemma_written_irr;
use hv_spec::exit::{is_init, is_sipi, untaken, written_events};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, IrqSource};

use super::spec::*;
use crate::apic::history::LocalView;
use crate::apic::timer::Now;

verus! {

/// A tied APIC side's IRR has a flag per vector, and none below 16.
pub proof fn lemma_low_clear(v: LocalView)
    requires
        tied_view(v),
    ensures
        v.apic.ints.irr.len() == 256,
        forall|w: int| 0 <= w < 16 ==> !#[trigger] v.apic.ints.irr[w],
{
    assert forall|w: int| 0 <= w < 16 implies !#[trigger] v.apic.ints.irr[w] by {
        assert(irr(v.events)[w] == (16 <= w && pends(vlapic_events(v.events), w as nat)));
    }
}

/// Receiving a fixed interrupt sets no IRR flag below 16, as it records an illegal vector instead.
pub proof fn lemma_receive_low(pre: Lapic, post: Lapic, vector: u8, level: bool)
    requires
        receive_fixed(pre, post, vector, level),
        pre.irr.len() == 256,
        forall|w: int| 0 <= w < 16 ==> !#[trigger] pre.irr[w],
    ensures
        post.irr.len() == 256,
        forall|w: int| 0 <= w < 16 ==> !#[trigger] post.irr[w],
{
    if vector >= 16 {
        assert forall|w: int| 0 <= w < 16 implies !#[trigger] post.irr[w] by {
            assert(post.irr == pre.irr || post.irr == pre.irr.update(vector as int, true));
        }
    }
}

/// The timer's expiry keeps an APIC side tied, and its NMI: the vectors that the expiry and its
/// error interrupt pend are 16 or above, so the events, which take the IRR's new vectors from the
/// VP itself (`written_events`), give the IRR, and keep the NMI's and lack the PIC's.
pub proof fn lemma_expiry_tied(v: LocalView, vp: VpRef, now: Now, after: LocalView)
    requires
        tied_view(v),
        expires(v, vp, now, after),
    ensures
        tied_view(after),
        nmi_pending(after.events) == nmi_pending(v.events),
{
    let a = v.apic;
    let mid = choose|mid: Apic| #[trigger]
        expire_allows(a, v.deadline, mid, after.deadline) && error_allows(
            a.ints.errors,
            mid,
            after.apic,
        );
    lemma_low_clear(v);
    let entry = a.lvt[lvt_index(Lvt::Timer)];
    if entry & LVT_MASK == 0 {
        lemma_receive_low(a.ints, mid.ints, (entry & 0xff) as u8, false);
    }
    let error = mid.lvt[lvt_index(Lvt::Error)];
    if a.ints.errors == 0 && mid.ints.errors != 0 && error & LVT_MASK == 0 {
        lemma_receive_low(mid.ints, after.apic.ints, (error & 0xff) as u8, false);
    }
    lemma_written_irr(v.events, after.apic, vp);
    assert forall|e: Event| #[trigger] after.events.contains(e) implies !(e.source is Pic) && (
    e.vector < 256 || is_init(e) || is_sipi(e)) by {
        if !v.events.contains(e) {
            assert(e.source == IrqSource::Vp { from: vp } && e.vector < 256);
        }
    }
    if nmi_pending(v.events) {
        let e = choose|e: Event| #[trigger] v.events.contains(e) && e.vector == 2;
        assert(after.events.contains(e));
    }
    if nmi_pending(after.events) {
        let e = choose|e: Event| #[trigger] after.events.contains(e) && e.vector == 2;
        assert(v.events.contains(e));
    }
}

/// Taking an NMI from a tied APIC side keeps it tied, with no NMI pending: the NMI's events go,
/// and the IRR's stay.
pub proof fn lemma_nmi_taken(v: LocalView)
    requires
        tied_view(v),
    ensures
        tied_view(taken(v, Some(hv_virt::event::Injection::Nmi), None)),
        !nmi_pending(taken(v, Some(hv_virt::event::Injection::Nmi), None).events),
{
    let after = taken(v, Some(hv_virt::event::Injection::Nmi), None);
    let gone = untaken(v.events, Event { source: IrqSource::Vmm, vector: 2 });
    assert(after.events == gone);
    assert forall|w: int| 0 <= w < 256 implies #[trigger] irr(gone)[w] == irr(v.events)[w] by {
        if 16 <= w && pends(vlapic_events(v.events), w as nat) {
            let e = choose|e: Event| #[trigger]
                vlapic_events(v.events).contains(e) && e.vector == w as nat;
            assert(vlapic_events(gone).contains(e));
        }
        if 16 <= w && pends(vlapic_events(gone), w as nat) {
            let e = choose|e: Event| #[trigger]
                vlapic_events(gone).contains(e) && e.vector == w as nat;
            assert(vlapic_events(v.events).contains(e));
        }
    }
    assert(irr(gone) =~= irr(v.events));
}

/// Taking the vLAPIC's pending vector from a tied APIC side keeps it tied, and its NMI: the
/// vector, 16 or above, moves from the IRR to the ISR, and its events go.
pub proof fn lemma_vector_taken(v: LocalView, vector: u8)
    requires
        tied_view(v),
        pending(v.apic.ints) == Some(vector),
    ensures
        tied_view(
            LocalView {
                apic: Apic { ints: dispatch(v.apic.ints, vector), ..v.apic },
                events: untaken(v.events, Event { source: IrqSource::Vmm, vector: vector as nat }),
                ..v
            },
        ),
        nmi_pending(untaken(v.events, Event { source: IrqSource::Vmm, vector: vector as nat }))
            == nmi_pending(v.events),
        vector >= 16,
{
    let l = v.apic.ints;
    let gone = untaken(v.events, Event { source: IrqSource::Vmm, vector: vector as nat });
    lemma_low_clear(v);
    lemma_highest(l.irr);
    assert(highest(l.irr) == Some(vector));
    assert(l.irr[vector as int]);
    let after = dispatch(l, vector).irr;
    assert forall|w: int| 0 <= w < 256 implies #[trigger] irr(gone)[w] == after[w] by {
        if w != vector && 16 <= w && pends(vlapic_events(v.events), w as nat) {
            let e = choose|e: Event| #[trigger]
                vlapic_events(v.events).contains(e) && e.vector == w as nat;
            assert(vlapic_events(gone).contains(e));
        }
        if 16 <= w && pends(vlapic_events(gone), w as nat) {
            let e = choose|e: Event| #[trigger]
                vlapic_events(gone).contains(e) && e.vector == w as nat;
            assert(vlapic_events(v.events).contains(e));
            assert(irr(v.events)[w]);
        }
    }
    assert(irr(gone) =~= after);
    if nmi_pending(v.events) {
        let e = choose|e: Event| #[trigger] v.events.contains(e) && e.vector == 2;
        assert(gone.contains(e));
    }
}

} // verus!
