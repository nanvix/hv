// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs about a stage B VP's APIC side: the one that CreateVp makes is tied (`super::tied`),
//! each write keeps it tied and its events from sources that hv-spec permits at the VP
//! (`super::sourced`), and a write that changes only the vLAPIC's vectors and the NMI's keeps the
//! events' latched INIT and SIPI (`super::same_latches`). The timer's count is part of it: it goes
//! with the vLAPIC's LVT and the timer's clock (`super::counted`).

use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;
use hv_hwspec::lapic::mode::power_up;
use hv_hwspec::lapic::timer::count_power_up;
use hv_spec::abi::apic::{irr, nmi_pending, pending, vlapic_events};
use hv_spec::exit::{
    ApicResult, SIPI_SIGNAL, apic_events, eoi_broadcast, is_init, is_sipi, untaken, written_events,
};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, IrqSource};
use hv_vlapic::count::Counter;

use super::plan::spec::tied_view;
use super::send::spec::arrival;
use super::{
    Local, counted, from_child, latch, latched, lemma_sourced, same_latches, sourced, tied, view_of,
};

verus! {

/// An APIC side `after`, whose events are tied to its vLAPIC as `tied_view` says, with the NMI
/// that they give, is tied if `before` is, and `after` has `before`'s latches: the same fields,
/// and the same events above the x86 vectors (`same_latches`), as every write keeps them but a
/// latch's and its application's. Its count goes with its vLAPIC (`super::counted`), as `before`'s
/// does in a write that leaves the count and the LVT.
pub proof fn lemma_tied_kept(before: Local, after: Local)
    requires
        tied(before),
        tied_view(view_of(Some(after))->Some_0),
        after.nmi == nmi_pending(after.events@),
        after.init == before.init,
        after.sipi == before.sipi,
        same_latches(before.events@, after.events@),
        counted(after.count@, after.vlapic@.1.lvt, after.rate),
    ensures
        tied(after),
{
    assert forall|e: Event| #[trigger] after.events@.contains(e) implies !(e.source is Pic) && (
    e.vector < 256 || latch(e, after.init, after.sipi)) by {
        if e.vector >= 256 {
            assert(before.events@.contains(e));
        }
    }
    if after.init {
        let e = choose|e: Event| #[trigger] before.events@.contains(e) && is_init(e);
        assert(after.events@.contains(e));
    }
    if let Some(v) = after.sipi {
        let e = choose|e: Event| #[trigger]
            before.events@.contains(e) && e.vector == SIPI_SIGNAL + v as nat;
        assert(after.events@.contains(e));
    }
}

/// What `super::counted` says of count `c`, a vLAPIC with registers `a`, and a clock of rate
/// `rate`: hv-vlapic keeps the count for those registers (`Counter::wf`), and without a clock it's
/// stopped.
pub proof fn lemma_counted(c: Counter, a: Apic, rate: u64)
    ensures
        counted(c@, a.lvt, rate) == (c.wf(a) && (rate == 0 ==> c@ == count_power_up())),
{
    reveal(counted);
}

/// A stopped count, with both its registers 0, goes with any vLAPIC and clock (`super::counted`).
pub proof fn lemma_stopped(lvt: Seq<u32>, rate: u64)
    ensures
        counted(count_power_up(), lvt, rate),
{
    reveal(counted);
}

/// A tied APIC side holds a latched INIT or SIPI among its events exactly when its fields say so.
pub proof fn lemma_latched(l: Local)
    requires
        tied(l),
    ensures
        (l.init || l.sipi is Some) == latched(l.events@),
{
    if l.init {
        let e = choose|e: Event| #[trigger] l.events@.contains(e) && is_init(e);
        assert(l.events@.contains(e) && (is_init(e) || is_sipi(e)));
    }
    if let Some(v) = l.sipi {
        let e = choose|e: Event| #[trigger]
            l.events@.contains(e) && e.vector == SIPI_SIGNAL + v as nat;
        assert(l.events@.contains(e) && (is_init(e) || is_sipi(e)));
    }
    if latched(l.events@) {
        let e = choose|e: Event| #[trigger] l.events@.contains(e) && (is_init(e) || is_sipi(e));
        assert(latch(e, l.init, l.sipi));
    }
}

/// A tied APIC side's view is tied as `tied_view` says: each latch that the side's fields hold is
/// an INIT or a SIPI.
pub proof fn lemma_tied_view(l: Local)
    requires
        tied(l),
    ensures
        tied_view(view_of(Some(l))->Some_0),
{
    assert forall|e: Event| #[trigger] l.events@.contains(e) implies !(e.source is Pic) && (e.vector
        < 256 || is_init(e) || is_sipi(e)) by {}
}

/// Events `b` have `a`'s latches if `a` has those of events that have `c`'s.
pub proof fn lemma_same_latches(a: Set<Event>, b: Set<Event>, c: Set<Event>)
    requires
        same_latches(c, a),
        same_latches(a, b),
    ensures
        same_latches(c, b),
{
    assert forall|e: Event|
        #![trigger b.contains(e)]
        #![trigger c.contains(e)]
        e.vector >= 256 implies (b.contains(e) == c.contains(e)) by {
        assert(b.contains(e) == a.contains(e));
    }
}

/// A write of the vLAPIC (hv-spec's `exit::written_events`) keeps the events' latches: it changes
/// only the events of vectors from 16 to 255.
pub proof fn lemma_written_latches(events: Set<Event>, a: Apic, v: VpRef)
    ensures
        same_latches(events, written_events(events, a, v)),
{
    broadcast use vstd::set::Set::lemma_map_by_contains;

}

/// Taking an injection's event `e`, an x86 vector's (hv-spec's `exit::untaken`), keeps the events'
/// latches, and so does pending one again.
pub proof fn lemma_vector_latches(events: Set<Event>, e: Event)
    requires
        e.vector < 256,
    ensures
        same_latches(events, untaken(events, e)),
        same_latches(events, events.insert(e)),
{
}

/// A fixed interrupt's arrival, and the write of the vLAPIC that takes it (`send::spec::arrival`,
/// hv-spec's `exit::written_events`), keep the events' latches.
pub proof fn lemma_arrival_latches(
    events: Set<Event>,
    source: IrqSource,
    vector: u8,
    takes: bool,
    a: Apic,
    v: VpRef,
)
    ensures
        same_latches(events, written_events(arrival(events, source, vector, takes), a, v)),
{
    let arrived = arrival(events, source, vector, takes);
    lemma_vector_latches(events, Event { source, vector: vector as nat });
    lemma_written_latches(arrived, a, v);
    lemma_same_latches(arrived, written_events(arrived, a, v), events);
}

/// The events that a vLAPIC access leaves (hv-spec's `exit::apic_events`) have `events`' latches,
/// as `lemma_written_latches` says of a write's.
pub proof fn lemma_apic_events_latches(events: Set<Event>, result: ApicResult, v: VpRef)
    ensures
        same_latches(events, apic_events(events, result, v)),
{
    if result is Written && !eoi_broadcast(result) {
        lemma_written_latches(events, result->apic, v);
    }
}

/// An APIC side with no pending events and a vLAPIC at power-up is tied: no vector pends, so the
/// events' IRR is as clear as power-up leaves the vLAPIC's, and no NMI pends.
pub proof fn lemma_power_up_tied(id: u32, version: u32)
    ensures
        irr(Set::<Event>::empty()) == power_up(id, version).ints.irr,
        !nmi_pending(Set::<Event>::empty()),
{
    let none = Set::<Event>::empty();
    assert forall|v: nat| !pending(vlapic_events(none), v) by {}
    assert(irr(none) =~= power_up(id, version).ints.irr);
}

/// The events that a write of the vLAPIC leaves (hv-spec's `exit::written_events`) are some of
/// `events`, and the new vectors of VP `v`'s own, so they're sourced at `v`'s partition if `events`
/// are.
pub proof fn lemma_written_sourced(events: Set<Event>, a: Apic, v: VpRef)
    requires
        sourced(events, v.partition),
    ensures
        sourced(written_events(events, a, v), v.partition),
{
    broadcast use vstd::set::Set::lemma_map_by_contains;

    let after = written_events(events, a, v);
    assert forall|e: Event| #[trigger] after.contains(e) implies events.contains(e) || from_child(
        e,
        v.partition,
    ) by {}
    lemma_sourced(events, after, v.partition);
}

/// The events that a vLAPIC access leaves (hv-spec's `exit::apic_events`) are sourced at VP `v`'s
/// partition if `events` are, as `lemma_written_sourced` says of a write's.
pub proof fn lemma_apic_events_sourced(events: Set<Event>, result: ApicResult, v: VpRef)
    requires
        sourced(events, v.partition),
    ensures
        sourced(apic_events(events, result, v), v.partition),
{
    if result is Written && !eoi_broadcast(result) {
        lemma_written_sourced(events, result->apic, v);
    }
}

/// Events `events` with `e`, which comes from a source that hv-spec permits at a VP of partition
/// `p`, are sourced there if `events` are.
pub proof fn lemma_inserted_sourced(events: Set<Event>, e: Event, p: nat)
    requires
        sourced(events, p),
        from_child(e, p),
    ensures
        sourced(events.insert(e), p),
{
    lemma_sourced(events, events.insert(e), p);
}

/// The events that a take leaves (hv-spec's `exit::untaken`) are some of `events`, so they're
/// sourced at partition `p` if `events` are.
pub proof fn lemma_untaken_sourced(events: Set<Event>, e: Event, p: nat)
    requires
        sourced(events, p),
    ensures
        sourced(untaken(events, e), p),
{
    lemma_sourced(events, untaken(events, e), p);
}

/// The events that a fixed interrupt from `source`, a source that hv-spec permits at VP `v`, leaves
/// (`send::spec::arrival`, then hv-spec's `exit::written_events`) are sourced at `v`'s partition if
/// `events` are.
pub proof fn lemma_arrival_sourced(
    events: Set<Event>,
    source: IrqSource,
    vector: u8,
    takes: bool,
    a: Apic,
    v: VpRef,
)
    requires
        sourced(events, v.partition),
        from_child(Event { source, vector: vector as nat }, v.partition),
    ensures
        sourced(written_events(arrival(events, source, vector, takes), a, v), v.partition),
{
    if takes && vector >= 16 {
        lemma_inserted_sourced(events, Event { source, vector: vector as nat }, v.partition);
    }
    lemma_written_sourced(arrival(events, source, vector, takes), a, v);
}

} // verus!
