// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The layout of the descriptors that hv submits.

use hv_hwspec::bits::*;
use vstd::prelude::*;

pub use hv_hwspec::iotlb::{ContextInvalidation, DrainHints, IotlbInvalidation};

use super::*;

verus! {

/// What a descriptor asks a unit to do.
pub enum Desc {
    Context(ContextInvalidation),
    Iotlb(IotlbInvalidation, DrainHints),
    /// An invalidation wait: once the unit has completed the descriptors before it, it writes
    /// `data` to the four bytes at `addr`.
    Wait { addr: u64, data: u32 },
}

/// Both drain hints, DR and DW.
pub open spec fn drain_all() -> DrainHints {
    DrainHints { dr: true, dw: true }
}

/// What a unit does with descriptor `d`, for the descriptors that hv submits (§6.5.2.1,
/// §6.5.2.3, §6.5.2.8): global context-cache invalidations (type 1, G = 01b), global and
/// domain-selective IOTLB invalidations (type 2, G = 01b or 10b) with the drain hints in bits 7
/// (DR) and 6 (DW), and invalidation waits (type 5) with a status write (SW, bit 5), the status
/// data in bits 63:32 and its address in bits 127:66, no interrupt (IF, bit 4) or page-request
/// drain (PD, bit 7), and either fence flag (FN, bit 6). All their other bits are reserved and
/// clear. The model says nothing about any other descriptor.
pub open spec fn decode(d: Descriptor) -> Option<Desc> {
    let hints = DrainHints { dr: bit(d.lo, 7), dw: bit(d.lo, 6) };
    if d.lo == 0x11 && d.hi == 0 {
        Some(Desc::Context(ContextInvalidation::Global))
    } else if d.lo & !0xc0u64 == 0x12 && d.hi == 0 {
        Some(Desc::Iotlb(IotlbInvalidation::Global, hints))
    } else if d.lo & !0xffff_00c0u64 == 0x22 && d.hi == 0 {
        Some(Desc::Iotlb(IotlbInvalidation::Domain { did: bits(d.lo, 31, 16) }, hints))
    } else if d.lo & 0xffff_ffbf == 0x25 && d.hi & 3 == 0 {
        Some(Desc::Wait { addr: d.hi, data: (d.lo >> 32u64) as u32 })
    } else {
        None
    }
}

} // verus!
