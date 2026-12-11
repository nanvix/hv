// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs that a sender's delivery keeps a stage B VP's APIC side tied, a latch's included.

use vstd::prelude::*;

use hv_hwspec::lapic::access::{Apic, LVT_MASK, lvt_index};
use hv_hwspec::lapic::local::error_allows;
use hv_hwspec::lapic::receive_fixed;
use hv_hwspec::lapic::regs::Lvt;
use hv_hwspec::msr::apic_mode;
use hv_spec::abi::apic::{irr, nmi_pending, pending, vlapic_events};
use hv_spec::env::latch;
use hv_spec::exit::proofs::lemma_written_irr;
use hv_spec::exit::{INIT_SIGNAL, SIPI_SIGNAL, is_init, is_sipi, written_events};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, IrqSource};

use super::spec::*;
use crate::apic::history::LocalView;
use crate::apic::plan::proofs::{lemma_low_clear, lemma_receive_low};
use crate::apic::plan::spec::tied_view;
use crate::apic::{Local, from_child, lemma_sourced, sourced, tied, view_of};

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

/// Events `after`, which hold `before`'s of the x86 vectors and no others of them, give the same
/// IRR and pending NMI as `before`: a latch's events are all above the x86 vectors.
proof fn lemma_vectors_kept(before: Set<Event>, after: Set<Event>)
    requires
        forall|e: Event| #[trigger] after.contains(e) && e.vector < 256 ==> before.contains(e),
        forall|e: Event| #[trigger] before.contains(e) && e.vector < 256 ==> after.contains(e),
    ensures
        irr(after) == irr(before),
        nmi_pending(after) == nmi_pending(before),
{
    assert forall|w: int| 0 <= w < 256 implies #[trigger] irr(after)[w] == irr(before)[w] by {
        if 16 <= w && pending(vlapic_events(after), w as nat) {
            let f = choose|f: Event| #[trigger]
                vlapic_events(after).contains(f) && f.vector == w as nat;
            assert(vlapic_events(before).contains(f));
        }
        if 16 <= w && pending(vlapic_events(before), w as nat) {
            let f = choose|f: Event| #[trigger]
                vlapic_events(before).contains(f) && f.vector == w as nat;
            assert(vlapic_events(after).contains(f));
        }
    }
    assert(irr(after) =~= irr(before));
    if nmi_pending(after) {
        let f = choose|f: Event| #[trigger] after.contains(f) && f.vector == 2;
        assert(before.contains(f));
    }
    if nmi_pending(before) {
        let f = choose|f: Event| #[trigger] before.contains(f) && f.vector == 2;
        assert(after.contains(f));
    }
}

/// An INIT's latch from `source` (hv-spec's `env::latch`), which hv-spec permits at a VP of
/// partition `p`, keeps a tied APIC side tied, with its events from permitted sources: the side
/// latches an INIT and no SIPI, as its events then do, and its vLAPIC and NMI stay.
pub proof fn lemma_init_latched(before: Local, after: Local, source: IrqSource, p: nat)
    requires
        tied(before),
        sourced(before.events@, p),
        from_child(Event { source, vector: INIT_SIGNAL }, p),
        after.vlapic@ == before.vlapic@,
        after.nmi == before.nmi,
        after.init,
        after.sipi is None,
        after.events@ == latch(before.events@, Event { source, vector: INIT_SIGNAL }),
    ensures
        tied(after),
        sourced(after.events@, p),
        tied_view(view_of(Some(after))->Some_0),
{
    let (e, kept) = (
        Event { source, vector: INIT_SIGNAL },
        before.events@.filter(|f: Event| !is_sipi(f)),
    );
    let events = after.events@;
    assert forall|f: Event| #[trigger] events.contains(f) implies f == e || (
    before.events@.contains(f) && !is_sipi(f)) by {}
    lemma_vectors_kept(before.events@, events);
    assert forall|f: Event| #[trigger] events.contains(f) implies !(f.source is Pic) && (f.vector
        < 256 || crate::apic::latch(f, after.init, after.sipi)) by {
        if f != e && f.vector >= 256 {
            assert(crate::apic::latch(f, before.init, before.sipi));
        }
    }
    if !exists|f: Event| #[trigger] kept.contains(f) && is_init(f) {
        assert(events.contains(e));
    }
    lemma_sourced(before.events@, events, p);
}

/// A SIPI's latch from `source` (hv-spec's `env::latch`), which hv-spec permits at a VP of
/// partition `p`, keeps a tied APIC side tied, with its events from permitted sources: a side
/// that latches a SIPI keeps it, and the latch leaves its events as they were; another latches
/// this one, as its events then do. Its vLAPIC, NMI and INIT stay.
pub proof fn lemma_sipi_latched(before: Local, after: Local, source: IrqSource, vector: u8, p: nat)
    requires
        tied(before),
        sourced(before.events@, p),
        from_child(Event { source, vector: SIPI_SIGNAL + vector as nat }, p),
        after.vlapic@ == before.vlapic@,
        after.nmi == before.nmi,
        after.init == before.init,
        after.sipi == if before.sipi is Some {
            before.sipi
        } else {
            Some(vector)
        },
        after.events@ == latch(
            before.events@,
            Event { source, vector: SIPI_SIGNAL + vector as nat },
        ),
    ensures
        tied(after),
        sourced(after.events@, p),
        tied_view(view_of(Some(after))->Some_0),
{
    let e = Event { source, vector: SIPI_SIGNAL + vector as nat };
    let events = after.events@;
    if let Some(v) = before.sipi {
        let f = choose|f: Event| #[trigger]
            before.events@.contains(f) && f.vector == SIPI_SIGNAL + v as nat;
        assert(before.events@.contains(f) && is_sipi(f));
    } else {
        assert forall|f: Event| #[trigger] before.events@.contains(f) implies !is_sipi(f) by {
            if is_sipi(f) {
                assert(crate::apic::latch(f, before.init, before.sipi));
            }
        }
        assert(events.contains(e));
    }
    lemma_vectors_kept(before.events@, events);
    assert forall|f: Event| #[trigger] events.contains(f) implies !(f.source is Pic) && (f.vector
        < 256 || crate::apic::latch(f, after.init, after.sipi)) by {
        if f != e && f.vector >= 256 {
            assert(crate::apic::latch(f, before.init, before.sipi));
        }
    }
    if after.init {
        let f = choose|f: Event| #[trigger] before.events@.contains(f) && is_init(f);
        assert(events.contains(f));
    }
    lemma_sourced(before.events@, events, p);
}

} // verus!
