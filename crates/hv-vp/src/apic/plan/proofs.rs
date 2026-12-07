// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs that `plan_take`'s take keeps a stage B VP's APIC side tied, whether it takes an NMI or
//! the vLAPIC's vector.

use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;
use hv_hwspec::lapic::proofs::lemma_highest;
use hv_hwspec::lapic::{dispatch, highest, pending};
use hv_spec::abi::apic::{irr, nmi_pending, pending as pends, vlapic_events};
use hv_spec::exit::untaken;
use hv_spec::state::{Event, IrqSource};

use super::spec::*;
use crate::apic::history::LocalView;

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
