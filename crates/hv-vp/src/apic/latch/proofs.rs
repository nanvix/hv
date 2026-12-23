// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs that applying a tied APIC side's latches keeps it tied (`super::Local::apply_latches`):
//! its fields hold a latch exactly when its events do, INIT leaves only a latched SIPI with a vLAPIC
//! whose IRR is clear, and a SIPI's latch, above the x86 vectors, gives no IRR vector and no NMI.
//! The SIPI that the side's application starts the VP with is hv-spec's (`lemma_started`).

use vstd::prelude::*;

use hv_hwspec::lapic::mode::init;
use hv_hwspec::lapic::timer::count_power_up;
use hv_spec::abi::apic::{irr, nmi_pending, pending, vlapic_events};
use hv_spec::exit::{SIPI_SIGNAL, is_init, is_sipi};
use hv_spec::hypercall::vp::sipi_vector;
use hv_spec::state::Event;

use super::spec::{init_side, started};
use crate::apic::proofs::lemma_stopped;
use crate::apic::{Local, latch, tied, view_of};

verus! {

/// A tied side's `init` field says whether its events hold a latched INIT, and its `sipi` field
/// whether they hold a latched SIPI.
pub proof fn lemma_latch_fields(l: Local)
    requires
        tied(l),
    ensures
        l.init == exists|e: Event| #[trigger] l.events@.contains(e) && is_init(e),
        (l.sipi is Some) == exists|e: Event| #[trigger] l.events@.contains(e) && is_sipi(e),
{
    if exists|e: Event| #[trigger] l.events@.contains(e) && is_init(e) {
        let e = choose|e: Event| #[trigger] l.events@.contains(e) && is_init(e);
        assert(latch(e, l.init, l.sipi));
    }
    if exists|e: Event| #[trigger] l.events@.contains(e) && is_sipi(e) {
        let e = choose|e: Event| #[trigger] l.events@.contains(e) && is_sipi(e);
        assert(latch(e, l.init, l.sipi));
    }
    if let Some(v) = l.sipi {
        let e = choose|e: Event| #[trigger]
            l.events@.contains(e) && e.vector == SIPI_SIGNAL + v as nat;
        assert(is_sipi(e));
    }
}

/// A tied side `l`'s latched SIPI starts its VP once its INIT, if any, applied (`spec::started`)
/// exactly when hv-spec's `sipi_applied` starts it: the side that INIT leaves
/// (`spec::init_side`) waits for a SIPI and holds one. Every SIPI that it holds then has
/// `started`'s vector, which hv-spec's `sipi_vector` reads.
pub proof fn lemma_started(l: Local)
    requires
        tied(l),
    ensures
        ({
            let w = init_side(view_of(Some(l))->Some_0);
            &&& (started(l) is Some) == (w.activity is WaitForSipi && exists|e: Event| #[trigger]
                w.events.contains(e) && is_sipi(e))
            &&& started(l) matches Some(x) ==> {
                &&& forall|e: Event| #[trigger]
                    w.events.contains(e) && is_sipi(e) ==> e.vector == SIPI_SIGNAL + x as nat
                &&& sipi_vector(w.events) == x as nat
            }
        }),
{
    let w = init_side(view_of(Some(l))->Some_0);
    lemma_latch_fields(l);
    assert forall|e: Event| #[trigger] w.events.contains(e) implies l.events@.contains(e) by {}
    if let Some(v) = l.sipi {
        let e = choose|e: Event| #[trigger]
            l.events@.contains(e) && e.vector == SIPI_SIGNAL + v as nat;
        assert(w.events.contains(e) && is_sipi(e));
    }
    if let Some(x) = started(l) {
        assert forall|e: Event| #[trigger] w.events.contains(e) && is_sipi(e) implies e.vector
            == SIPI_SIGNAL + x as nat by {
            assert(latch(e, l.init, l.sipi));
        }
    }
}

/// INIT keeps tied side `before` tied (`after`): the vLAPIC's IRR is clear after INIT, and so is the
/// IRR that the latched SIPI that's left gives, with no NMI.
pub proof fn lemma_init_tied(before: Local, after: Local)
    requires
        tied(before),
        after.vlapic@.1 == init(before.vlapic@.1),
        after.count@ == count_power_up(),
        after.events@ == before.events@.filter(|e: Event| is_sipi(e)),
        !after.nmi,
        !after.init,
        after.sipi == before.sipi,
    ensures
        tied(after),
{
    let events = after.events@;
    lemma_stopped(after.vlapic@.1.lvt, after.rate);
    assert forall|v: int| 0 <= v < 256 implies #[trigger] irr(events)[v] == init(
        before.vlapic@.1,
    ).ints.irr[v] by {
        if 16 <= v && pending(vlapic_events(events), v as nat) {
            let e = choose|e: Event| #[trigger] vlapic_events(events).contains(e) && e.vector == v;
            assert(events.contains(e));
        }
    }
    assert(irr(events) =~= init(before.vlapic@.1).ints.irr);
    if nmi_pending(events) {
        let e = choose|e: Event| #[trigger] events.contains(e) && e.vector == 2;
        assert(is_sipi(e));
    }
    assert forall|e: Event| #[trigger] events.contains(e) implies !(e.source is Pic) && (e.vector
        < 256 || latch(e, after.init, after.sipi)) by {
        assert(before.events@.contains(e));
        assert(latch(e, before.init, before.sipi));
    }
    if let Some(v) = after.sipi {
        let e = choose|e: Event| #[trigger]
            before.events@.contains(e) && e.vector == SIPI_SIGNAL + v as nat;
        assert(events.contains(e));
    }
}

/// A SIPI's latch, which leaves the side with `before`'s other events, keeps tied side `before`
/// tied (`after`): its events, above the x86 vectors, give no IRR vector and no NMI.
pub proof fn lemma_sipi_tied(before: Local, after: Local)
    requires
        tied(before),
        after.vlapic@ == before.vlapic@,
        after.count@ == before.count@ && after.rate == before.rate,
        after.events@ == before.events@.filter(|e: Event| !is_sipi(e)),
        after.nmi == before.nmi,
        after.init == before.init,
        after.sipi is None,
    ensures
        tied(after),
{
    let (events, kept) = (before.events@, after.events@);
    assert forall|v: int| 0 <= v < 256 implies #[trigger] irr(kept)[v] == irr(events)[v] by {
        if 16 <= v && pending(vlapic_events(events), v as nat) {
            let e = choose|e: Event| #[trigger] vlapic_events(events).contains(e) && e.vector == v;
            assert(vlapic_events(kept).contains(e));
        }
        if 16 <= v && pending(vlapic_events(kept), v as nat) {
            let e = choose|e: Event| #[trigger] vlapic_events(kept).contains(e) && e.vector == v;
            assert(vlapic_events(events).contains(e));
        }
    }
    assert(irr(kept) =~= irr(events));
    if nmi_pending(events) {
        let e = choose|e: Event| #[trigger] events.contains(e) && e.vector == 2;
        assert(kept.contains(e));
    }
    if nmi_pending(kept) {
        let e = choose|e: Event| #[trigger] kept.contains(e) && e.vector == 2;
        assert(events.contains(e));
    }
    if after.init {
        let e = choose|e: Event| #[trigger] events.contains(e) && is_init(e);
        assert(kept.contains(e));
    }
    assert forall|e: Event| #[trigger] kept.contains(e) implies !(e.source is Pic) && (e.vector
        < 256 || latch(e, after.init, after.sipi)) by {
        assert(events.contains(e));
        if e.vector >= 256 {
            assert(latch(e, before.init, before.sipi));
        }
    }
}

} // verus!
