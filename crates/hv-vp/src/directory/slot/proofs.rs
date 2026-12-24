// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_spec::abi::apic::{apic_of, base, count, deadline, vlapic_events, written_regs};
use hv_spec::env::{fixed_receipt, received};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, IrqSource, Vp};
use hv_vlapic::vlapic::Destination;

use super::spec::fixed_take;
use crate::apic::send::proofs::lemma_owned_fixed;
use crate::apic::send::spec::receipt;
use crate::apic::send::{Entries, Pend, Receipt, Sender};
use crate::apic::{Activity, activity_view};

verus! {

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
            &&& count(x.regs) == b.count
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
                        regs: written_regs(x.regs, a.apic, a.base, a.deadline, a.count),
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
    if !(r is NotNamed) {
        let took = match r {
            Receipt::Taken(act) => Some(act),
            _ => None,
        };
        lemma_owned_fixed(
            x,
            vp,
            entries.0.value()->Some_0,
            entries.1.value()->Some_0,
            vector,
            level,
            took,
        );
    }
}

} // verus!
