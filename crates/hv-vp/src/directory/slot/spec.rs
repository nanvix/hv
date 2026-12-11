// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_spec::state::Receipt as ModelReceipt;

use super::super::protocol::{Status, Word};
use super::*;

verus! {

/// The result from the APIC hold, before looking up the runner.
pub open spec fn at_receiver(r: Receipt<Received>) -> Receipt<Activity> {
    match r {
        Receipt::NotNamed => Receipt::NotNamed,
        Receipt::Dropped => Receipt::Dropped,
        Receipt::Taken(d) => Receipt::Taken(d.activity),
    }
}

/// An unfiltered delivery names any present APIC side, even one that drops the interrupt.
pub open spec fn vp_receipt(entries: send::Entries, r: Option<Received>) -> Receipt<Activity> {
    match r {
        Some(d) => Receipt::Taken(d.activity),
        None => if entries.0.value() is Some {
            Receipt::Dropped
        } else {
            Receipt::NotNamed
        },
    }
}

/// A miss contributes no model receipt. A named drop contributes `Dropped`, and an acceptance
/// carries the APIC that this hold wrote, not one sampled after looking up the runner.
pub open spec fn fixed_take(entries: send::Entries, r: Receipt<Activity>) -> Option<ModelReceipt> {
    match (entries.1.value(), r) {
        (Some(a), Receipt::Taken(_)) => Some(ModelReceipt::Fixed { apic: a.apic }),
        (Some(_), Receipt::Dropped) => Some(ModelReceipt::Dropped),
        _ => None,
    }
}

/// `v` is a word that a slot can hold: its high bits clear, a status code, and no frame without a
/// VP.
pub open spec fn valid(v: u64) -> bool {
    let s = v & STATUS;
    &&& v & RESERVED == 0
    &&& s <= SHUT || RUNNING <= s
    &&& s == EMPTY ==> v == 0
}

/// Slot word `v` names no CPU at or above `cpus` as running its VP.
pub open spec fn below(v: u64, cpus: nat) -> bool {
    let s = v & STATUS;
    RUNNING <= s ==> s - RUNNING < cpus
}

/// The word that slot word `v` holds.
pub open spec fn decode(v: u64) -> Word {
    let s = v & STATUS;
    Word {
        frame: (v & FRAME) as nat,
        status: if s == EMPTY {
            Status::Empty
        } else if s == SETUP {
            Status::Setup
        } else if s == IDLE {
            Status::Idle
        } else if s == HELD {
            Status::Held
        } else if s == SHUT {
            Status::Shut
        } else {
            Status::Running { cpu: (s - RUNNING) as nat }
        },
    }
}

} // verus!
