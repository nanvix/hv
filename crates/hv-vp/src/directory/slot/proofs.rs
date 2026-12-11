// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;
use hv_spec::abi::apic::{apic_of, base, deadline, irr, vlapic_events, written_regs};
use hv_spec::env::{fixed_receipt, received};
use hv_spec::exit::written_events;
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, IrqSource, Receipt as ModelReceipt, Vp};
use hv_vlapic::vlapic::Destination;

use super::spec::fixed_take;
use crate::apic::send::spec::{receipt, takes_fixed};
use crate::apic::send::{Entries, Pend, Receipt, Sender};
use crate::apic::{Activity, activity_view};

verus! {

/// The IRR ignores the PIC, even when both sources have the same vector. Writing it back
/// therefore changes only the side's events and keeps the PIC's events in the VP.
proof fn lemma_written_with_pic(events: Set<Event>, a: Apic, vp: VpRef)
    ensures
        written_events(events, a, vp) == written_events(vlapic_events(events), a, vp).union(
            events.filter(|e: Event| e.source is Pic),
        ),
{
    let side = vlapic_events(events);
    assert(vlapic_events(side) =~= side);
    assert(irr(side) =~= irr(events));
    assert(written_events(events, a, vp) =~= written_events(side, a, vp).union(
        events.filter(|e: Event| e.source is Pic),
    ));
}

/// Both `Slot::deliver` and `Slot::deliver_to` give `receipt` for the same hold that returned
/// `r`. For a legal VMM fixed vector, reconstruct the complete `received` VP from that hold.
/// A disabled VP-addressed receiver or named bus receiver drops; a bus miss has no receipt.
pub proof fn lemma_fixed_receipt(
    entries: Entries,
    vp: VpRef,
    x: Vp,
    vector: u8,
    level: bool,
    destination: Option<Destination>,
    r: Receipt<Activity>,
)
    requires
        vector >= 16,
        receipt(
            entries,
            entries.0.instance_id(),
            vp,
            Sender::Vmm,
            Pend::Fixed { vector, level },
            destination,
            r,
        ),
        entries.0.value() matches Some(b) && {
            &&& apic_of(x) == b.apic
            &&& base(x.regs) == b.base && deadline(x.regs) == b.deadline
            &&& vlapic_events(x.events) == b.events
            &&& x.activity == b.activity
        },
    ensures
        entries.1.value() is Some,
        ({
            let b = entries.0.value()->Some_0;
            let a = entries.1.value()->Some_0;
            let take = fixed_take(entries, r);
            &&& take is Some <==> (destination matches Some(d) ==> d.names(b.base, b.apic))
            &&& !(r is Taken) ==> a == b
            &&& r matches Receipt::Taken(act) ==> activity_view(act) == x.activity
            &&& take matches Some(t) ==> {
                let e = Event { source: IrqSource::Vmm, vector: vector as nat };
                &&& fixed_receipt(x, vector, level, t)
                &&& received(x, vp, e, t) == if r is Taken {
                    Vp {
                        regs: written_regs(x.regs, a.apic, a.base, a.deadline),
                        events: a.events.union(x.events.filter(|f: Event| f.source is Pic)),
                        activity: a.activity,
                        ..x
                    }
                } else {
                    x
                }
            }
        }),
{
    reveal(fixed_receipt);
    if r is Taken {
        let b = entries.0.value()->Some_0;
        let a = entries.1.value()->Some_0;
        let e = Event { source: IrqSource::Vmm, vector: vector as nat };
        assert(takes_fixed(b));
        assert(fixed_receipt(x, vector, level, ModelReceipt::Fixed { apic: a.apic }));
        let arrived = x.events.insert(e);
        assert(vlapic_events(arrived) =~= b.events.insert(e));
        assert(arrived.filter(|f: Event| f.source is Pic) =~= x.events.filter(
            |f: Event| f.source is Pic,
        ));
        lemma_written_with_pic(arrived, a.apic, vp);
    }
}

} // verus!
