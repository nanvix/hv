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

/// hv's exact match for a destination without an ICR shorthand. A destination that doesn't fit
/// the mode's field is not truncated. Software enable matters to arbitration, not to this match.
pub open spec fn explicit_match(a: Apic, dest: u64, logical: bool, x2apic: bool) -> bool {
    if x2apic {
        let ldr = hv_hwspec::apic::logical_id(a.x2apic_id);
        &&& dest <= 0xffff_ffff
        &&& (dest == 0xffff_ffff || (!logical && dest == a.x2apic_id as u64) || (logical && dest
            >> 16 == ldr >> 16 && dest & ldr & 0xffff != 0))
    } else {
        let id = (a.ldr >> 24u32) as u64;
        let model = a.dfr >> 28u32;
        &&& dest <= 0xff
        &&& if dest == 0xff {
            true
        } else if !logical {
            dest == a.xapic_id as u64
        } else if model == 0xf {
            dest & id != 0
        } else {
            model == 0 && dest >> 4 == id >> 4 && dest & id & 0xf != 0
        }
    }
}

} // verus!
