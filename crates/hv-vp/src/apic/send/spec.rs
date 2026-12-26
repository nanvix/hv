// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a sender's delivery observes and changes in one APIC hold (`pend` and `pend_at`).

use vstd::prelude::*;
use vstd::tokens::InstanceId;

use hv_hwspec::apic::icr_vector;
use hv_hwspec::lapic::access::Apic;
use hv_hwspec::lapic::ipi::{Delivery, delivery};
use hv_hwspec::lapic::local::error_allows;
use hv_hwspec::lapic::{receive_fixed, software_enabled};
use hv_hwspec::msr::apic_mode;
use hv_spec::env::latch;
use hv_spec::exit::{INIT_SIGNAL, SIPI_SIGNAL, written_events};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, IrqSource};
use hv_vlapic::vlapic::Destination;

use super::{Entries, Pend, Receipt, Sender};
use crate::apic::history::LocalView;
use crate::apic::plan::spec::{tied_view, vlapic_regs_wf};
use crate::apic::{Activity, activity_view};

verus! {

impl Sender {
    pub open spec fn source(self) -> IrqSource {
        match self {
            Sender::Ipi(from) => IrqSource::Vp { from: from@ },
            Sender::Vmm => IrqSource::Vmm,
        }
    }

    pub open spec fn valid(self, target: VpRef, p: Pend) -> bool {
        self matches Sender::Ipi(from) ==> from@.partition == target.partition && !(
        p matches Pend::Fixed { level: true, .. })
    }
}

/// What each receiver of an ICR write with value `icr` takes, in x2APIC mode (if `x2apic`) or in
/// xAPIC mode (`super::decode`). An INIT level de-assert, level 0 (bit 14) with the level trigger
/// mode (bit 15), takes nothing, as the root's (`icr::spec::init_deassert`). hv-spec has no
/// decoding of its own: each receiver's IPI is a step of its environment (`env::ipi`), of the kind
/// that the step names, and a de-assert makes none.
pub open spec fn decoded(icr: u64, x2apic: bool) -> Option<Pend> {
    match delivery(icr, x2apic) {
        Some(Delivery::Fixed) | Some(Delivery::LowestPriority) => Some(
            Pend::Fixed { vector: icr_vector(icr) as u8, level: false },
        ),
        Some(Delivery::Nmi) => Some(Pend::Nmi),
        Some(Delivery::Init) => if icr & 0xc000 == 0x8000 {
            None
        } else {
            Some(Pend::Init)
        },
        Some(Delivery::StartUp) => Some(Pend::Sipi { vector: icr_vector(icr) as u8 }),
        _ => None,
    }
}

/// The activity returned at the receiver's linearization point. An illegal fixed vector still
/// reaches the error register when software-disabled, but neither kind of IPI reaches a target
/// off the APIC bus. An INIT or a SIPI always latches (hv-spec's `env::ipi`).
pub open spec fn observed(
    before: Option<LocalView>,
    sender: Sender,
    p: Pend,
    a: Option<Activity>,
) -> bool {
    match before {
        None => a is None,
        Some(v) => {
            let bus = apic_mode(v.base) is XApic || apic_mode(v.base) is X2Apic;
            let accepts = match p {
                Pend::Nmi => sender is Vmm || bus,
                Pend::Fixed { vector, .. } => bus && (vector < 16 || software_enabled(v.apic.ints)),
                Pend::Init | Pend::Sipi { .. } => true,
            };
            if accepts {
                a matches Some(a) && activity_view(a) == v.activity
            } else {
                a is None
            }
        },
    }
}

/// The APIC side that a hold with entries `e` found, if the slot has one, is as its lock keeps it:
/// tied (`apic::tied`), with a vLAPIC whose registers are as hv-vlapic's always are.
pub open spec fn found_wf(e: Entries) -> bool {
    e.0.value() matches Some(b) ==> tied_view(b) && vlapic_regs_wf(b)
}

/// The history entries and disposition of one hold. Without a filter `pend` keeps its
/// one-write contract, including stutters. A filtered hold writes only on an actual receipt.
pub open spec fn receipt(
    entries: Entries,
    inst: InstanceId,
    vp: VpRef,
    sender: Sender,
    p: Pend,
    destination: Option<Destination>,
    r: Receipt<Activity>,
) -> bool {
    let (first, last) = entries;
    let (before, after) = (first.value(), last.value());
    let named = before matches Some(v) && (destination matches Some(d) ==> d.names(v.base, v.apic));
    let activity = match r {
        Receipt::Taken(a) => Some(a),
        _ => None,
    };
    &&& first.instance_id() == inst && last.instance_id() == inst
    &&& if destination is Some && !(r is Taken) {
        last == first
    } else {
        last.key() == first.key() + 1
    }
    &&& before is None <==> after is None
    &&& (r is NotNamed) == !named
    &&& named ==> observed(before, sender, p, activity)
    &&& if r is Taken {
        pends(before->Some_0, after->Some_0, vp, sender.source(), p)
    } else {
        after == before
    }
}

/// A fixed delivery to a side already named by the caller: it either takes the vector at its
/// observed activity or drops it unchanged. No directory observation is needed in setup.
pub open spec fn owned_fixed(
    before: LocalView,
    after: LocalView,
    vp: VpRef,
    sender: Sender,
    vector: u8,
    level: bool,
    took: Option<Activity>,
) -> bool {
    let p = Pend::Fixed { vector, level };
    &&& observed(Some(before), sender, p, took)
    &&& if took is Some {
        pends(before, after, vp, sender.source(), p)
    } else {
        after == before
    }
}

/// The vLAPIC of APIC side `v` takes fixed interrupts: it's globally enabled, and software-enabled
/// (SVR bit 8). A software-disabled vLAPIC drops them, as hv-vlapic's does, which hv-hwspec's
/// `receive_fixed` allows, even for a vector whose IRR bit is already set.
pub open spec fn takes_fixed(v: LocalView) -> bool {
    &&& apic_mode(v.base) is XApic || apic_mode(v.base) is X2Apic
    &&& software_enabled(v.apic.ints)
}

/// Pending events `events` once a fixed interrupt with `vector` arrives from `source` at a vLAPIC
/// that takes fixed interrupts if `takes`: a legal vector's event, which the write's events then
/// keep only if the IRR has the vector (`exit::written_events`). An illegal vector pends nothing,
/// as the vLAPIC records an error instead, and nor does an interrupt that the vLAPIC drops, even
/// if its vector pends already.
pub open spec fn arrival(events: Set<Event>, source: IrqSource, vector: u8, takes: bool) -> Set<
    Event,
> {
    if takes && vector >= 16 {
        events.insert(Event { source, vector: vector as nat })
    } else {
        events
    }
}

/// The registers `pre` of a vLAPIC with IA32_APIC_BASE `base` may become `post` as the vLAPIC
/// takes a fixed interrupt with `vector`, level-triggered if `level`, as hv-vlapic's `assert_fixed`
/// says: a globally disabled vLAPIC takes nothing, and an enabled one takes the interrupt as
/// hv-hwspec's `receive_fixed` does, then raises the error interrupt if that detected its first
/// error.
pub open spec fn fixed_allows(base: u64, pre: Apic, vector: u8, level: bool, post: Apic) -> bool {
    if apic_mode(base) is XApic || apic_mode(base) is X2Apic {
        exists|mid: Apic|
            #![trigger error_allows(pre.ints.errors, mid, post)]
            {
                &&& receive_fixed(pre.ints, mid.ints, vector, level)
                &&& mid == (Apic { ints: mid.ints, ..pre })
                &&& error_allows(pre.ints.errors, mid, post)
            }
    } else {
        post == pre
    }
}

/// A delivery of `p` from `source` took stage B VP `vp`'s APIC side from `before` to `after`, both
/// tied: a fixed interrupt changes only the vLAPIC's registers, as `fixed_allows` says, and the
/// events, which keep the IRR (`exit::written_events`), with the sender's event for the vector if
/// the vLAPIC takes fixed interrupts (`takes_fixed`), and the VP's own for an error interrupt; an
/// NMI adds the sender's event of vector 2; an INIT or a SIPI latches the sender's event
/// (hv-spec's `env::latch`), and changes nothing else. A software-disabled vLAPIC keeps its IRR and
/// TMR: the only fixed interrupt that it takes is an illegal vector, which is an error.
pub open spec fn pends(
    before: LocalView,
    after: LocalView,
    vp: VpRef,
    source: IrqSource,
    p: Pend,
) -> bool {
    &&& tied_view(before)
    &&& tied_view(after)
    &&& match p {
        Pend::Fixed { vector, level } => {
            &&& fixed_allows(before.base, before.apic, vector, level, after.apic)
            &&& !software_enabled(before.apic.ints) ==> after.apic.ints.irr == before.apic.ints.irr
                && after.apic.ints.tmr == before.apic.ints.tmr
            &&& after == LocalView {
                apic: after.apic,
                events: written_events(
                    arrival(before.events, source, vector, takes_fixed(before)),
                    after.apic,
                    vp,
                ),
                ..before
            }
        },
        Pend::Nmi => after == LocalView {
            events: before.events.insert(Event { source, vector: 2 }),
            ..before
        },
        Pend::Init => after == LocalView {
            events: latch(before.events, Event { source, vector: INIT_SIGNAL }),
            ..before
        },
        Pend::Sipi { vector } => after == LocalView {
            events: latch(before.events, Event { source, vector: SIPI_SIGNAL + vector as nat }),
            ..before
        },
    }
}

} // verus!
