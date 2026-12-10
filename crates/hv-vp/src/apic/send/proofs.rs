// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs that a sender's delivery keeps a stage B VP's APIC side tied.

use vstd::prelude::*;

use hv_hwspec::lapic::access::{Apic, LVT_MASK, lvt_index};
use hv_hwspec::lapic::local::error_allows;
use hv_hwspec::lapic::receive_fixed;
use hv_hwspec::lapic::regs::Lvt;
use hv_hwspec::msr::apic_mode;
use hv_spec::abi::apic::{irr, nmi_pending, pending, vlapic_events};
use hv_spec::exit::proofs::lemma_written_irr;
use hv_spec::exit::{is_init, is_sipi, written_events};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, IrqSource};

use super::spec::*;
use crate::apic::history::LocalView;
use crate::apic::plan::proofs::{lemma_low_clear, lemma_receive_low};
use crate::apic::plan::spec::tied_view;

verus! {

pub proof fn lemma_vector(icr: u64)
    ensures
        hv_hwspec::apic::icr_vector(icr) as u8 == icr as u8,
{
    assert(hv_hwspec::bits::mask(7, 0) == 0xff) by (compute);
    assert(((icr & 0xff) >> 0u64) as u8 == icr as u8) by (bit_vector);
}

/// A fixed interrupt keeps a tied APIC side tied, and its NMI, whether or not the vLAPIC takes it
/// (`takes`): the vectors that the vLAPIC takes and that its error interrupt pends are 16 or above,
/// so the events, which take the IRR's new vectors from the sender or, for the error interrupt,
/// from the VP itself (`written_events`), give the IRR, and keep the NMI's events and lack the
/// PIC's.
pub proof fn lemma_fixed_tied(
    before: LocalView,
    after: LocalView,
    vp: VpRef,
    source: IrqSource,
    vector: u8,
    level: bool,
    takes: bool,
)
    requires
        tied_view(before),
        !(source is Pic),
        fixed_allows(before.base, before.apic, vector, level, after.apic),
        after.events == written_events(
            arrival(before.events, source, vector, takes),
            after.apic,
            vp,
        ),
    ensures
        tied_view(after),
        nmi_pending(after.events) == nmi_pending(before.events),
{
    let a = before.apic;
    let arrived = arrival(before.events, source, vector, takes);
    lemma_low_clear(before);
    if apic_mode(before.base) is XApic || apic_mode(before.base) is X2Apic {
        let mid = choose|mid: Apic|
            #![trigger error_allows(a.ints.errors, mid, after.apic)]
            {
                &&& receive_fixed(a.ints, mid.ints, vector, level)
                &&& mid == (Apic { ints: mid.ints, ..a })
                &&& error_allows(a.ints.errors, mid, after.apic)
            };
        lemma_receive_low(a.ints, mid.ints, vector, level);
        let error = mid.lvt[lvt_index(Lvt::Error)];
        if a.ints.errors == 0 && mid.ints.errors != 0 && error & LVT_MASK == 0 {
            lemma_receive_low(mid.ints, after.apic.ints, (error & 0xff) as u8, false);
        }
    }
    lemma_written_irr(arrived, after.apic, vp);
    assert forall|e: Event| #[trigger] after.events.contains(e) implies !(e.source is Pic) && (
    e.vector < 256 || is_init(e) || is_sipi(e)) by {
        if !arrived.contains(e) {
            assert(e.source == IrqSource::Vp { from: vp } && e.vector < 256);
        }
    }
    if nmi_pending(before.events) {
        let e = choose|e: Event| #[trigger] before.events.contains(e) && e.vector == 2;
        assert(after.events.contains(e));
    }
    if nmi_pending(after.events) {
        let e = choose|e: Event| #[trigger] after.events.contains(e) && e.vector == 2;
        assert(before.events.contains(e));
    }
}

/// An NMI keeps a tied APIC side tied, with an NMI pending: its event's vector, 2, is below the
/// IRR's.
pub proof fn lemma_nmi_tied(before: LocalView, source: IrqSource)
    requires
        tied_view(before),
        !(source is Pic),
    ensures
        tied_view(
            LocalView { events: before.events.insert(Event { source, vector: 2 }), ..before },
        ),
        nmi_pending(before.events.insert(Event { source, vector: 2 })),
{
    let e = Event { source, vector: 2 };
    let events = before.events.insert(e);
    assert(events.contains(e));
    assert forall|w: int| 0 <= w < 256 implies #[trigger] irr(events)[w] == irr(
        before.events,
    )[w] by {
        if 16 <= w && pending(vlapic_events(events), w as nat) {
            let f = choose|f: Event| #[trigger]
                vlapic_events(events).contains(f) && f.vector == w as nat;
            assert(vlapic_events(before.events).contains(f));
        }
        if 16 <= w && pending(vlapic_events(before.events), w as nat) {
            let f = choose|f: Event| #[trigger]
                vlapic_events(before.events).contains(f) && f.vector == w as nat;
            assert(vlapic_events(events).contains(f));
        }
    }
    assert(irr(events) =~= irr(before.events));
}

} // verus!
