// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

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
