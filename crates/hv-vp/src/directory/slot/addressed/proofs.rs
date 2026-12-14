// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::abi::apic::vlapic_events;
use hv_spec::env::received;
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, IrqSource, Receipt, Vp};
use vstd::prelude::*;

use super::spec::{agrees, modeled, nmi, step};
use crate::apic::Activity;
use crate::apic::history::{LocalView, grown, proofs::lemma_pends_grown};
use crate::apic::send::proofs::lemma_owned_fixed;
use crate::apic::send::spec::owned_fixed;
use crate::apic::send::{Pend, Sender};

verus! {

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
