// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs about a stage B VP's `APIC` state: a state that the vLAPIC can hold leaves no IRR vector
//! below 16, and the events that a state leaves stay tied to the vLAPIC that took it.

use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;
use hv_spec::abi::apic::{irr, nmi_pending, pending, vlapic_events};
use hv_spec::exit::{is_init, is_sipi};
use hv_spec::state::{Event, IrqSource};
use hv_vlapic::registers::state::spec::{loaded, state_valid, vector_set};

use super::spec::{state_events, untimed};
use crate::apic::regs::spec::unlatched;

verus! {

/// An `APIC` state that a vLAPIC holding `a`, in x2APIC mode if `x2apic`, can hold (`state_valid`)
/// sets no IRR bit below 16 but bit 2, the NMI's, which `loaded` leaves out of the IRR: the loaded
/// IRR has a flag for each of the 256 vectors, and none below 16.
pub proof fn lemma_loaded_irr(a: Apic, x2apic: bool, s: Seq<u32>)
    requires
        state_valid(a, x2apic, s),
    ensures
        loaded(a, x2apic, s).ints.irr.len() == 256,
        forall|v: int| 0 <= v < 16 ==> !#[trigger] loaded(a, x2apic, s).ints.irr[v],
{
    let w = s[21];
    assert forall|v: int| 0 <= v < 16 implies !#[trigger] loaded(a, x2apic, s).ints.irr[v] by {
        if v != 2 {
            let k = v as u64;
            assert(w & 0xfffb == 0 && k < 16 && k != 2 ==> w as u64 & (1u64 << k) == 0)
                by (bit_vector);
            assert(v / 32 == 0 && v % 32 == v);
            assert(vector_set(s, 21)[v] == (w as u64 & (1u64 << k) != 0));
        }
    }
}

/// The registers that a vLAPIC holding `a` loads from an `APIC` state (`loaded`) don't depend on
/// the timer's (`untimed`).
pub proof fn lemma_loaded_untimed(a: Apic, x2apic: bool, s: Seq<u32>)
    requires
        s.len() == 44,
    ensures
        loaded(a, x2apic, untimed(s)) == loaded(a, x2apic, s),
{
    let u = untimed(s);
    assert(vector_set(u, 5) =~= vector_set(s, 5));
    assert(vector_set(u, 13) =~= vector_set(s, 13));
    assert(vector_set(u, 21) =~= vector_set(s, 21));
}

/// The events that an `APIC` state leaves (`state_events`) are tied to the vLAPIC that took it,
/// `a`, as `apic::tied` asks, if the events before were tied's and `a`'s IRR has a flag for each of
/// the 256 vectors and none below 16: the IRR is the events' vectors from 16 to 255, the NMI pends
/// exactly if `nmi`, and every event is the vLAPIC's, below 256, since the state drops the latched
/// INIT and SIPI.
pub proof fn lemma_state_events(events: Set<Event>, a: Apic, nmi: bool)
    requires
        forall|e: Event| #[trigger]
            events.contains(e) ==> !(e.source is Pic) && (e.vector < 256 || is_init(e) || is_sipi(
                e,
            )),
        a.ints.irr.len() == 256,
        forall|v: int| 0 <= v < 16 ==> !#[trigger] a.ints.irr[v],
    ensures
        irr(state_events(events, a, nmi)) == a.ints.irr,
        nmi_pending(state_events(events, a, nmi)) == nmi,
        forall|e: Event| #[trigger]
            state_events(events, a, nmi).contains(e) ==> !(e.source is Pic) && e.vector < 256,
{
    broadcast use vstd::set::Set::lemma_map_by_contains;

    let after = state_events(events, a, nmi);
    let flagged = Set::<nat>::range(16, 256).filter(|v: nat| a.ints.irr[v as int]);
    assert forall|v: int| 0 <= v < 256 implies #[trigger] irr(after)[v] == a.ints.irr[v] by {
        if 16 <= v {
            if a.ints.irr[v] {
                let e = Event { source: IrqSource::Vmm, vector: v as nat };
                assert(flagged.contains(v as nat));
                assert(after.contains(e) && vlapic_events(after).contains(e));
            }
            if pending(vlapic_events(after), v as nat) {
                let e = choose|e: Event| #[trigger]
                    vlapic_events(after).contains(e) && e.vector == v;
                assert(after.contains(e));
            }
        }
    }
    assert(irr(after) =~= a.ints.irr);
    if nmi {
        assert(after.contains(Event { source: IrqSource::Vmm, vector: 2 }));
    }
    if nmi_pending(after) {
        let e = choose|e: Event| #[trigger] after.contains(e) && e.vector == 2;
    }
    assert forall|e: Event| #[trigger] after.contains(e) implies !(e.source is Pic) && e.vector
        < 256 by {
        if unlatched(events).contains(e) {
            assert(events.contains(e));
        }
    }
}

/// The events that an `APIC` state leaves (`state_events`) are some of `events`, and the VMM's.
pub proof fn lemma_state_sources(events: Set<Event>, a: Apic, nmi: bool)
    ensures
        forall|e: Event| #[trigger]
            state_events(events, a, nmi).contains(e) ==> events.contains(e) || e.source is Vmm,
{
    broadcast use vstd::set::Set::lemma_map_by_contains;

}

} // verus!
