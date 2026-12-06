// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::Frame;
use hv_spec::state::FrameState;
use vstd::prelude::*;

use super::*;

verus! {

/// The bytes of a unit's registers that its size field gives, as a DRHD's does: 2^n pages of
/// 4 KiB, for `n` in its bits 3:0.
pub open spec fn register_bytes(size: u8) -> u64 {
    0x1000u64 << ((size & 0xf) as u64)
}

/// The frames from the one that holds byte `base` to the one that holds byte `last`.
pub open spec fn touched(base: nat, last: nat) -> Range {
    Range { start: (base / 0x1000) as u64, pages: (last / 0x1000 + 1 - base / 0x1000) as u64 }
}

impl Reserved {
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

/// The frames of each range of reserved memory.
pub open spec fn reserved_ranges(reserved: Seq<Reserved>) -> Seq<Range> {
    reserved.map_values(|memory: Reserved| memory.spec_frames())
}

/// The frames of each unit's registers.
pub open spec fn unit_ranges(units: Seq<Unit>) -> Seq<Range> {
    units.map_values(|unit: Unit| unit.spec_frames())
}

/// Reserved memory and a unit's registers touch a frame in common.
pub open spec fn share(memory: Reserved, unit: Unit) -> bool {
    &&& memory.spec_frames().start < unit.spec_frames().end()
    &&& unit.spec_frames().start < memory.spec_frames().end()
}

/// Every frame that the reserved `memory` touches is in `m`, and reserved: the root, and the
/// devices that use it, may access it.
pub open spec fn reserved(m: Map<Frame, FrameState>, memory: Seq<Reserved>) -> bool {
    forall|i: int, f: nat|
        #![trigger memory[i], m[f]]
        0 <= i < memory.len() && memory[i].spec_frames().start <= f < memory[i].spec_frames().end()
            ==> m.contains_key(f) && m[f] is Reserved
}

/// The first frame past the memory that the platform describes: the table's first `span` frames,
/// and the frames that the valid ones among `reserved` touch.
pub open spec fn described(span: nat, reserved: Seq<Reserved>) -> nat
    decreases reserved.len(),
{
    if reserved.len() == 0 {
        span
    } else {
        let rest = described(span, reserved.drop_last());
        let last = reserved.last();
        if last.valid() && last.spec_frames().end() > rest {
            last.spec_frames().end()
        } else {
            rest
        }
    }
}

/// The widest DMA addresses, in bits, that both IOMMU units whose DMA reaches physical addresses
/// `bits` wide and the root identity domain's tables translate.
pub open spec fn domain_bits(bits: u64) -> u64 {
    if bits < DOMAIN_BITS {
        bits
    } else {
        DOMAIN_BITS
    }
}

/// The frames below the widest addresses that the units and the domain translate, or the first
/// frame alone if those are narrower than a frame.
pub open spec fn width_frames(bits: u64) -> u64 {
    if domain_bits(bits) < 12 {
        1
    } else {
        1u64 << ((domain_bits(bits) - 12) as u64)
    }
}

/// The root identity domain's bound for a table with `limit` frames, of which the first `span`
/// have codes, on IOMMU units of DMA addresses `bits` wide, with `reserved` memory
/// (`FrameTable::domain_bound`): the lowest of the limit, the units' and the domain's width, and
/// the memory that the platform describes.
pub open spec fn domain_bound(limit: nat, span: nat, bits: u64, reserved: Seq<Reserved>) -> nat {
    let width = width_frames(bits) as nat;
    let described = described(span, reserved);
    if limit <= width && limit <= described {
        limit
    } else if width <= described {
        width
    } else {
        described
    }
}

} // verus!
