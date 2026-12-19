// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs that a sender's delivery to a stage B VP's APIC side is a `grow` of the side's history
//! (`super::grown`): it keeps every pending event of the side but a latched SIPI, which an INIT
//! that latches drops. A fixed interrupt keeps the IRR's vectors, so the events that they stand for
//! stay (hv-spec's `exit::written_events`), as hv-spec's `env::proofs::lemma_fixed_irr` shows of
//! the model's IPI.

use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;
use hv_hwspec::lapic::local::{Pin, error_allows};
use hv_hwspec::lapic::receive_fixed;
use hv_hwspec::msr::apic_mode;
use hv_spec::abi::apic::{irr, vlapic_events};
use hv_spec::env::latch;
use hv_spec::exit::{INIT_SIGNAL, SIPI_SIGNAL, is_sipi, written_events};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, IrqSource};
use hv_vlapic::local::spec::{pin_fixed, pin_received};
use hv_vlapic::local::{PinReceipt, Signal};

use super::{LocalView, grown, grows};
use crate::apic::pin::spec::{pulsed, vmm};
use crate::apic::plan::spec::tied_view;
use crate::apic::send::Pend;
use crate::apic::send::spec::{arrival, pends, takes_fixed};

verus! {

/// A fixed receipt from `pre`, through `mid`, to `post` keeps every bit of a 256-bit IRR:
/// hv-hwspec's `receive_fixed` sets the vector's bit, or changes nothing but the errors, and the
/// error interrupt that it may raise (`error_allows`) is one more such receipt.
proof fn lemma_receipt_irr(pre: Apic, mid: Apic, post: Apic, vector: u8, level: bool)
    requires
        pre.ints.irr.len() == 256,
        receive_fixed(pre.ints, mid.ints, vector, level),
        error_allows(pre.ints.errors, mid, post),
    ensures
        forall|v: int| 0 <= v < 256 && #[trigger] pre.ints.irr[v] ==> post.ints.irr[v],
{
    assert forall|v: int| 0 <= v < 256 && #[trigger] pre.ints.irr[v] implies post.ints.irr[v] by {
        assert(mid.ints.irr[v]);
    }
}

/// A write of the vLAPIC (hv-spec's `exit::written_events`) of events that `events` arrived among,
/// whose IRR keeps every vector that `events` pend there (hv-spec's `abi::apic::irr`), keeps each
/// of `events`.
proof fn lemma_written_grows(events: Set<Event>, arrived: Set<Event>, a: Apic, v: VpRef)
    requires
        events.subset_of(arrived),
        forall|w: int| 0 <= w < 256 && #[trigger] irr(events)[w] ==> a.ints.irr[w],
    ensures
        grows(events, written_events(arrived, a, v)),
{
    assert forall|e: Event| #[trigger] events.contains(e) && !is_sipi(e) implies written_events(
        arrived,
        a,
        v,
    ).contains(e) by {
        if !(e.source is Pic) && 16 <= e.vector < 256 {
            assert(vlapic_events(events).contains(e));
            assert(irr(events)[e.vector as int]);
        }
    }
}

/// An INIT or a SIPI that latches (hv-spec's `env::latch`) keeps every pending event but a
/// latched SIPI, which an INIT drops.
proof fn lemma_latch_grows(events: Set<Event>, e: Event)
    ensures
        grows(events, latch(events, e)),
{
    let kept = events.filter(|f: Event| !is_sipi(f));
    assert forall|f: Event| #[trigger] events.contains(f) && !is_sipi(f) implies latch(
        events,
        e,
    ).contains(f) by {
        assert(kept.contains(f));
    }
}

/// A fixed interrupt that `send::spec::pends` takes to a tied side keeps the side's IRR, which
/// the side's events give, and so its events.
proof fn lemma_fixed_grows(
    before: LocalView,
    after: LocalView,
    vp: VpRef,
    source: IrqSource,
    vector: u8,
    level: bool,
)
    requires
        pends(before, after, vp, source, Pend::Fixed { vector, level }),
    ensures
        grows(before.events, after.events),
{
    let arrived = arrival(before.events, source, vector, takes_fixed(before));
    if apic_mode(before.base) is XApic || apic_mode(before.base) is X2Apic {
        let mid = choose|mid: Apic|
            #![trigger error_allows(before.apic.ints.errors, mid, after.apic)]
            {
                &&& receive_fixed(before.apic.ints, mid.ints, vector, level)
                &&& mid == (Apic { ints: mid.ints, ..before.apic })
                &&& error_allows(before.apic.ints.errors, mid, after.apic)
            };
        lemma_receipt_irr(before.apic, mid, after.apic, vector, level);
    }
    lemma_written_grows(before.events, arrived, after.apic, vp);
}

/// A sender's delivery that `send::spec::pends` describes is a `grow` of the side's history: a
/// fixed interrupt keeps the IRR's vectors and the events that they stand for, an NMI adds the
/// sender's event, and an INIT or a SIPI latches (hv-spec's `env::latch`), which drops only a
/// latched SIPI.
pub proof fn lemma_pends_grown(
    before: LocalView,
    after: LocalView,
    vp: VpRef,
    source: IrqSource,
    p: Pend,
)
    requires
        pends(before, after, vp, source, p),
    ensures
        grown(Some(before), Some(after)),
{
    match p {
        Pend::Fixed { vector, level } => lemma_fixed_grows(
            before,
            after,
            vp,
            source,
            vector,
            level,
        ),
        Pend::Nmi => {},
        Pend::Init => lemma_latch_grows(before.events, Event { source, vector: INIT_SIGNAL }),
        Pend::Sipi { vector } => lemma_latch_grows(
            before.events,
            Event { source, vector: SIPI_SIGNAL + vector as nat },
        ),
    }
}

/// The VMM's pulse of a pin that `pin::spec::pulsed` describes, at a tied side, is a `grow` of the
/// side's history: a fixed receipt keeps the IRR's vectors and the events that they stand for, an
/// NMI adds the VMM's event, an INIT latches (hv-spec's `env::latch`), which drops only a latched
/// SIPI, and nothing else changes the events.
pub proof fn lemma_pulsed_grown(
    before: LocalView,
    after: LocalView,
    vp: VpRef,
    pin: Pin,
    r: PinReceipt,
)
    requires
        pulsed(before, after, vp, pin, r),
        tied_view(before),
    ensures
        grown(Some(before), Some(after)),
{
    match r {
        PinReceipt::Fixed(v) => {
            let mode = apic_mode(before.base);
            let mid = choose|mid: Apic|
                #![trigger error_allows(before.apic.ints.errors, mid, after.apic)]
                pin_received(before.apic, mode, pin, mid, r) && error_allows(
                    before.apic.ints.errors,
                    mid,
                    after.apic,
                );
            let (vector, level) = pin_fixed(before.apic, mode, pin)->Some_0;
            lemma_receipt_irr(before.apic, mid, after.apic, vector, level);
            lemma_written_grows(
                before.events,
                arrival(before.events, IrqSource::Vmm, v, true),
                after.apic,
                vp,
            );
        },
        PinReceipt::Signal(Signal::Init) => lemma_latch_grows(before.events, vmm(INIT_SIGNAL)),
        _ => {},
    }
}

} // verus!
