// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs that hv's take-back of a displaced injection keeps a stage B VP's APIC side tied.

use vstd::prelude::*;

use hv_spec::abi::apic::{irr, nmi_pending, pending, vlapic_events};
use hv_spec::state::Event;

use super::spec::untakes;
use crate::apic::history::LocalView;
use crate::apic::plan::proofs::lemma_low_clear;
use crate::apic::plan::spec::tied_view;

verus! {

/// Taking back event `e` keeps a tied APIC side tied: `e`, which isn't the PIC's, pends again, so
/// the IRR, which the events give, gains a vector of 16 or above, as `undispatch` sets its flag;
/// an NMI's event, of vector 2, leaves the IRR as it was but pends the NMI; and another vector
/// below 16 has no IRR flag. Other NMI events stay.
pub proof fn lemma_untake_tied(before: LocalView, e: Event)
    requires
        tied_view(before),
        !(e.source is Pic),
        e.vector < 256,
    ensures
        tied_view(untakes(before, e)),
        nmi_pending(before.events.insert(e)) == (e.vector == 2 || nmi_pending(before.events)),
{
    let events = before.events.insert(e);
    let after = untakes(before, e);
    lemma_low_clear(before);
    assert(events.contains(e));
    assert forall|w: int| 0 <= w < 256 implies #[trigger] irr(events)[w]
        == after.apic.ints.irr[w] by {
        if 16 <= w && pending(vlapic_events(events), w as nat) {
            let f = choose|f: Event| #[trigger]
                vlapic_events(events).contains(f) && f.vector == w as nat;
            if f != e {
                assert(vlapic_events(before.events).contains(f));
            }
        }
        if 16 <= w && pending(vlapic_events(before.events), w as nat) {
            let f = choose|f: Event| #[trigger]
                vlapic_events(before.events).contains(f) && f.vector == w as nat;
            assert(vlapic_events(events).contains(f));
        }
        if w == e.vector && e.vector >= 16 {
            assert(vlapic_events(events).contains(e));
        }
    }
    assert(irr(events) =~= after.apic.ints.irr);
    if nmi_pending(before.events) {
        let f = choose|f: Event| #[trigger] before.events.contains(f) && f.vector == 2;
        assert(events.contains(f));
    }
    if nmi_pending(events) && e.vector != 2 {
        let f = choose|f: Event| #[trigger] events.contains(f) && f.vector == 2;
        assert(before.events.contains(f));
    }
}

} // verus!
