// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The delivery modes and the local-APIC state of hv-hwspec's IPI model that the send path's
//! delivery modes and destinations stand for.

use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;
use hv_hwspec::lapic::ipi;
use hv_hwspec::lapic::software_enabled;

use super::{Delivery, Dest};

verus! {

impl View for Delivery {
    type V = ipi::Delivery;

    open spec fn view(&self) -> ipi::Delivery {
        match *self {
            Delivery::Fixed => ipi::Delivery::Fixed,
            Delivery::LowestPriority => ipi::Delivery::LowestPriority,
            Delivery::Smi => ipi::Delivery::Smi,
            Delivery::Nmi => ipi::Delivery::Nmi,
            Delivery::Init => ipi::Delivery::Init,
            Delivery::StartUp => ipi::Delivery::StartUp,
        }
    }
}

/// The model's delivery mode that `d` stands for, if any.
pub open spec fn view_delivery(d: Option<Delivery>) -> Option<ipi::Delivery> {
    match d {
        Some(mode) => Some(mode@),
        None => None,
    }
}

/// Whether `d` holds `a`'s IDs, LDR, DFR, and software enable.
pub open spec fn dest_matches(d: Dest, a: Apic) -> bool {
    &&& d.x2apic_id == a.x2apic_id
    &&& d.xapic_id == a.xapic_id
    &&& d.ldr == a.ldr
    &&& d.dfr == a.dfr
    &&& d.enabled == software_enabled(a.ints)
}

} // verus!
