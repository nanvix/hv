// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;
use vstd::tokens::InstanceId;

use hv_spec::prim::VpRef;
use hv_spec::state::Vp;
use hv_vlapic::local::PinReceipt;
use hv_vlapic::vlapic::Destination;

use super::super::Received;
use super::super::addressed::spec::{agrees, at};
use super::super::spec::at_receiver;
use crate::apic::pin::spec::held as pulse_held;
use crate::apic::send::spec::receipt;
use crate::apic::send::{Entries, Pend, Receipt, Sender};
use crate::apic::sourced;
use crate::directory::interrupt::Route;

verus! {

/// A route that the VMM's destination-based interrupt takes: an NMI, or a fixed vector from 16 on,
/// on the APIC bus, or a pin's pulse.
pub open spec fn routed(route: Route) -> bool {
    route matches Route::Bus { pend, .. } ==> (pend is Nmi || (pend matches Pend::Fixed {
        vector,
        ..
    } && vector >= 16))
}

/// What `route` names its receivers by (`Route::destination`).
pub open spec fn destination(route: Route) -> Destination {
    match route {
        Route::Bus { dest, logical, .. } => if logical {
            Destination::Logical(dest)
        } else {
            Destination::Physical(dest)
        },
        Route::Pin { dest, .. } => Destination::Pin(dest),
    }
}

/// What one hold of VP `vp`'s APIC side, whose history's instance is `inst`, did along `route`
/// (`Slot::assert_at`), with entries `entries` at its start and end: nothing, if the slot held no
/// side (`r` is `None`); otherwise what the directory's scan has of a slot's hold
/// (`Directory::route_visit`): the bus delivery's receipt (`send::spec::receipt`), in which a
/// matched NMI is never dropped, or the pin's (`pin::spec::held`), with its actual result.
pub open spec fn held(
    inst: InstanceId,
    vp: VpRef,
    route: Route,
    r: Option<Receipt<Received>>,
    entries: Entries,
    actual: Option<PinReceipt>,
) -> bool {
    let (first, last) = entries;
    &&& first.instance_id() == inst && last.instance_id() == inst
    &&& (r is Some) == (first.value() is Some)
    &&& match r {
        None => last == first && actual is None,
        Some(rc) => match route {
            Route::Bus { pend, .. } => {
                &&& actual is None
                &&& receipt(
                    entries,
                    inst,
                    vp,
                    Sender::Vmm,
                    pend,
                    Some(destination(route)),
                    at_receiver(rc),
                )
                &&& pend is Nmi ==> !(rc is Dropped)
            },
            Route::Pin { dest, pin } => pulse_held(
                entries,
                inst,
                vp,
                dest,
                pin@,
                at_receiver(rc),
                actual,
            ),
        },
    }
}

/// The APIC sides at both of `entries`, if any, hold only events from sources that hv-spec permits
/// at a VP of partition `p` (`apic::sourced`), as the lock's invariant keeps them.
pub open spec fn sourced_entries(entries: Entries, p: nat) -> bool {
    &&& entries.0.value() matches Some(b) ==> sourced(b.events, p)
    &&& entries.1.value() matches Some(a) ==> sourced(a.events, p)
}

/// Every VP that the APIC side at the start of `entries`, if any, overlays (`addressed::spec::at`)
/// reads the side back: its vLAPIC, IA32_APIC_BASE, IA32_TSC_DEADLINE, timer's count and vLAPIC
/// events are the side's (`agrees`), as they are for a side tied to its events, with a well-formed
/// vLAPIC, which the lock's invariant keeps.
pub open spec fn formed(entries: Entries) -> bool {
    entries.0.value() matches Some(b) ==> forall|v: Vp| #[trigger] agrees(at(v, b), b)
}

} // verus!
