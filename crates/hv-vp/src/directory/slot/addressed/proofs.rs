// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::VpRef;
use hv_spec::state::{IrqSource, Receipt, Vp};
use vstd::prelude::*;

use super::spec::{agrees, modeled, step};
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

} // verus!
