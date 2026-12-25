// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs that a sender's delivery keeps a stage B VP's APIC side tied, a latch's included.

use vstd::prelude::*;

use hv_hwspec::lapic::access::{Apic, LVT_MASK, lvt_index};
use hv_hwspec::lapic::local::error_allows;
use hv_hwspec::lapic::regs::Lvt;
use hv_hwspec::lapic::{receive_fixed, software_enabled};
use hv_hwspec::msr::apic_mode;
use hv_spec::abi::apic::{
    apic_of, base, count, deadline, irr, nmi_pending, pending, vlapic_events, written_regs,
};
use hv_spec::env::{fixed_receipt, latch, received};
use hv_spec::exit::proofs::lemma_written_irr;
use hv_spec::exit::{INIT_SIGNAL, SIPI_SIGNAL, is_init, is_sipi, written_events};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, IrqSource, Receipt as ModelReceipt, Vp, pic_lone, pic_one};

use super::spec::*;
use super::{Pend, Sender};
use crate::apic::history::LocalView;
use crate::apic::plan::proofs::{lemma_low_clear, lemma_receive_low};
use crate::apic::plan::spec::tied_view;
use crate::apic::{
    Activity, Local, activity_view, from_child, lemma_sourced, sourced, tied, view_of,
};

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

pub(super) proof fn lemma_fixed_kept(
    b: Local,
    a: Local,
    vp: VpRef,
    source: IrqSource,
    vector: u8,
    level: bool,
)
    requires
        tied(b),
        sourced(b.events@, vp.partition),
        from_child(Event { source, vector: vector as nat }, vp.partition),
        fixed_allows(b.vlapic@.0, b.vlapic@.1, vector, level, a.vlapic@.1),
        a.count@ == b.count@ && a.rate == b.rate,
        a.events@ == written_events(
            arrival(b.events@, source, vector, takes_fixed(view_of(Some(b))->Some_0)),
            a.vlapic@.1,
            vp,
        ),
        a.nmi == b.nmi && a.init == b.init && a.sipi == b.sipi,
    ensures
        tied(a),
        sourced(a.events@, vp.partition),
        tied_view(view_of(Some(a))->Some_0),
{
    let before = view_of(Some(b))->Some_0;
    let takes = takes_fixed(before);
    crate::apic::proofs::lemma_tied_view(b);
    crate::apic::proofs::lemma_arrival_sourced(b.events@, source, vector, takes, a.vlapic@.1, vp);
    crate::apic::proofs::lemma_arrival_latches(b.events@, source, vector, takes, a.vlapic@.1, vp);
    lemma_fixed_tied(before, view_of(Some(a))->Some_0, vp, source, vector, level, takes);
    crate::apic::proofs::lemma_tied_kept(b, a);
}

/// The IRR ignores the PIC, even when both sources have the same vector.
pub(in crate::apic) proof fn lemma_written_with_pic(events: Set<Event>, a: Apic, vp: VpRef)
    ensures
        written_events(events, a, vp) == written_events(vlapic_events(events), a, vp).union(
            events.filter(|e: Event| e.source is Pic),
        ),
{
    let side = vlapic_events(events);
    assert(vlapic_events(side) =~= side);
    assert(irr(side) =~= irr(events));
    assert(written_events(events, a, vp) =~= written_events(side, a, vp).union(
        events.filter(|e: Event| e.source is Pic),
    ));
}

/// A fixed interrupt with `vector` from `source` that a stage B VP's vLAPIC took, which took the
/// VP's APIC side from `b` to `a` (`pends`), is hv-spec's receipt of it, for each VP `x` of the
/// model that has the side as the delivery found it: a legal vector at an enabled vLAPIC, whether
/// or not it pends already, or an illegal one, which is an error, at a software-disabled one too.
pub proof fn lemma_fixed_taken(
    x: Vp,
    vp: VpRef,
    source: IrqSource,
    b: LocalView,
    a: LocalView,
    vector: u8,
    level: bool,
)
    requires
        !(source is Pic),
        pends(b, a, vp, source, Pend::Fixed { vector, level }),
        apic_mode(b.base) is XApic || apic_mode(b.base) is X2Apic,
        vector < 16 || software_enabled(b.apic.ints),
        apic_of(x) == b.apic,
        base(x.regs) == b.base && deadline(x.regs) == b.deadline && count(x.regs) == b.count,
        vlapic_events(x.events) == b.events,
    ensures
        ({
            let t = ModelReceipt::Fixed { apic: a.apic };
            &&& fixed_receipt(x, vector, level, t)
            &&& received(x, vp, Event { source, vector: vector as nat }, t) == (Vp {
                regs: written_regs(x.regs, a.apic, a.base, a.deadline, a.count),
                events: a.events.union(x.events.filter(|f: Event| f.source is Pic)),
                ..x
            })
        }),
{
    reveal(fixed_receipt);
    let e = Event { source, vector: vector as nat };
    assert(fixed_receipt(x, vector, level, ModelReceipt::Fixed { apic: a.apic }));
    let arrived = if vector >= 16 {
        x.events.insert(e)
    } else {
        x.events
    };
    assert(vlapic_events(arrived) =~= arrival(b.events, source, vector, takes_fixed(b)));
    assert(arrived.filter(|f: Event| f.source is Pic) =~= x.events.filter(
        |f: Event| f.source is Pic,
    ));
    lemma_written_with_pic(arrived, a.apic, vp);
}

/// A legal VMM fixed vector takes one model step on the named VP, whether the caller owns the
/// side in a setup record or under a slot lock. A named drop is `Dropped`, not a missing receipt.
pub proof fn lemma_owned_fixed(
    x: Vp,
    vp: VpRef,
    b: LocalView,
    a: LocalView,
    vector: u8,
    level: bool,
    took: Option<Activity>,
)
    requires
        vector >= 16,
        owned_fixed(b, a, vp, Sender::Vmm, vector, level, took),
        apic_of(x) == b.apic,
        base(x.regs) == b.base && deadline(x.regs) == b.deadline && count(x.regs) == b.count,
        vlapic_events(x.events) == b.events,
        x.activity == b.activity,
    ensures
        took matches Some(act) ==> activity_view(act) == x.activity,
        ({
            let t = if took is Some {
                ModelReceipt::Fixed { apic: a.apic }
            } else {
                ModelReceipt::Dropped
            };
            let e = Event { source: IrqSource::Vmm, vector: vector as nat };
            &&& fixed_receipt(x, vector, level, t)
            &&& received(x, vp, e, t) == if took is Some {
                Vp {
                    regs: written_regs(x.regs, a.apic, a.base, a.deadline, a.count),
                    events: a.events.union(x.events.filter(|f: Event| f.source is Pic)),
                    activity: a.activity,
                    ..x
                }
            } else {
                x
            }
        }),
{
    if took is Some {
        lemma_fixed_taken(x, vp, IrqSource::Vmm, b, a, vector, level);
    } else {
        reveal(fixed_receipt);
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

/// A latch leaves the PIC's events apart from the vLAPIC's, given that each has an external
/// interrupt's vector (hv-spec's `pic_one`), so that none is a latched INIT or SIPI.
pub proof fn lemma_latch_apart(events: Set<Event>, e: Event)
    requires
        pic_one(events),
        !(e.source is Pic),
        is_init(e) || is_sipi(e),
    ensures
        latch(events, e) == latch(vlapic_events(events), e).union(
            events.filter(|f: Event| f.source is Pic),
        ),
{
    let side = vlapic_events(events);
    let (kept, side_kept) = (
        events.filter(|f: Event| !is_sipi(f)),
        side.filter(|f: Event| !is_sipi(f)),
    );
    assert forall|f: Event| #[trigger] events.contains(f) && f.source is Pic implies !is_init(f)
        && !is_sipi(f) by {
        assert(pic_lone(events, f));
    }
    if exists|f: Event| #[trigger] kept.contains(f) && is_init(f) {
        let f = choose|f: Event| #[trigger] kept.contains(f) && is_init(f);
        assert(side_kept.contains(f));
    }
    if exists|f: Event| #[trigger] side_kept.contains(f) && is_init(f) {
        let f = choose|f: Event| #[trigger] side_kept.contains(f) && is_init(f);
        assert(kept.contains(f));
    }
    if exists|f: Event| #[trigger] events.contains(f) && is_sipi(f) {
        let f = choose|f: Event| #[trigger] events.contains(f) && is_sipi(f);
        assert(side.contains(f));
    }
    if exists|f: Event| #[trigger] side.contains(f) && is_sipi(f) {
        let f = choose|f: Event| #[trigger] side.contains(f) && is_sipi(f);
        assert(events.contains(f));
    }
    assert(latch(events, e) =~= latch(side, e).union(events.filter(|f: Event| f.source is Pic)));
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
        after.count@ == before.count@ && after.rate == before.rate,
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
        after.count@ == before.count@ && after.rate == before.rate,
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
