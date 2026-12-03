// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::super::protocol::{Status, Word};
use super::*;

verus! {

/// `v` is a word that a slot can hold: its high bits clear, a status code, and no frame without a
/// VP.
pub open spec fn valid(v: u64) -> bool {
    let s = v & STATUS;
    &&& v & RESERVED == 0
    &&& s <= HELD || RUNNING <= s
    &&& s == EMPTY ==> v == 0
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
        } else {
            Status::Running { cpu: (s - RUNNING) as nat }
        },
    }
}

} // verus!
