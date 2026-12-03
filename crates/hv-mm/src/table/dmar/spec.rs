// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;

verus! {

/// The bytes of a unit's registers that a DRHD's size field gives: 2^n pages of 4 KiB, for `n`
/// in its bits 3:0.
pub open spec fn register_bytes(size: u8) -> u64 {
    0x1000u64 << ((size & 0xf) as u64)
}

/// The frames from the one that holds byte `base` to the one that holds byte `last`.
pub open spec fn touched(base: nat, last: nat) -> Range {
    Range { start: (base / 0x1000) as u64, pages: (last / 0x1000 + 1 - base / 0x1000) as u64 }
}

impl Rmrr {
    /// Its last byte doesn't come before its first.
    pub open spec fn valid(self) -> bool {
        self.base <= self.last
    }

    /// The frames that its bytes touch.
    pub open spec fn spec_frames(self) -> Range {
        touched(self.base as nat, self.last as nat)
    }
}

impl Unit {
    /// The last byte of its registers.
    pub open spec fn last(self) -> nat {
        (self.base + register_bytes(self.size) - 1) as nat
    }

    /// Its registers don't run past the end of the address space.
    pub open spec fn valid(self) -> bool {
        self.last() <= u64::MAX
    }

    /// The frames that its registers touch.
    pub open spec fn spec_frames(self) -> Range {
        touched(self.base as nat, self.last())
    }
}

} // verus!
