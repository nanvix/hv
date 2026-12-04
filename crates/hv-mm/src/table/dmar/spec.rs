// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::Frame;
use hv_spec::state::FrameState;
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

/// The frames of each RMRR.
pub open spec fn rmrr_ranges(rmrrs: Seq<Rmrr>) -> Seq<Range> {
    rmrrs.map_values(|rmrr: Rmrr| rmrr.spec_frames())
}

/// The frames of each unit's registers.
pub open spec fn unit_ranges(units: Seq<Unit>) -> Seq<Range> {
    units.map_values(|unit: Unit| unit.spec_frames())
}

/// An RMRR and a unit's registers touch a frame in common.
pub open spec fn share(rmrr: Rmrr, unit: Unit) -> bool {
    &&& rmrr.spec_frames().start < unit.spec_frames().end()
    &&& unit.spec_frames().start < rmrr.spec_frames().end()
}

/// Every frame that an RMRR touches is in `m`, and reserved: the root, and the devices that use
/// it, may access it.
pub open spec fn reserved(m: Map<Frame, FrameState>, rmrrs: Seq<Rmrr>) -> bool {
    forall|i: int, f: nat|
        #![trigger rmrrs[i], m[f]]
        0 <= i < rmrrs.len() && rmrrs[i].spec_frames().start <= f < rmrrs[i].spec_frames().end()
            ==> m.contains_key(f) && m[f] is Reserved
}

} // verus!
