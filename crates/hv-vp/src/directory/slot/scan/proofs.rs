// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::abi::apic::{irr, vlapic_events};
use hv_spec::state::Vp;
use vstd::prelude::*;

use crate::apic::regs::fold::lemma_side_regs;
use crate::apic::state::model::{lemma_apic_of, lemma_holds_reads};
use crate::apic::{Local, tied, view_of};
use crate::directory::slot::addressed::spec::{agrees, at};

verus! {

/// Every VP that APIC side `l` overlays (`addressed::spec::at`) reads the side back (`agrees`), as
/// the lock's invariant keeps `l` tied to its events (`tied`), with a well-formed vLAPIC.
pub(super) proof fn lemma_formed(l: Local)
    requires
        tied(l),
    ensures
        ({
            let b = view_of(Some(l))->Some_0;
            forall|v: Vp| #[trigger] agrees(at(v, b), b)
        }),
{
    crate::apic::proofs::lemma_tied_view(l);
    l.vlapic.lemma_wf();
    l.vlapic.lemma_ids();
    let b = view_of(Some(l))->Some_0;
    assert forall|v: Vp| #[trigger] agrees(at(v, b), b) by {
        let x = at(v, b);
        lemma_side_regs(v.regs, b);
        lemma_holds_reads(x.regs, b);
        assert(vlapic_events(x.events) =~= b.events);
        assert(vlapic_events(b.events) =~= b.events);
        assert(irr(x.events) =~= irr(b.events));
        lemma_apic_of(x, b);
    }
}

} // verus!
