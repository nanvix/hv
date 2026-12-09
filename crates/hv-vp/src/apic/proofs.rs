// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs about a stage B VP's APIC side: the one that CreateVp makes is tied (`super::tied`), and
//! each write keeps its events from sources that hv-spec permits at the VP (`super::sourced`).

use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;
use hv_hwspec::lapic::mode::power_up;
use hv_spec::abi::apic::{irr, nmi_pending, pending, vlapic_events};
use hv_spec::exit::{ApicResult, apic_events, eoi_broadcast, untaken, written_events};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, IrqSource};

use super::send::spec::arrival;
use super::{from_child, lemma_sourced, sourced};

verus! {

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
