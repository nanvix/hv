// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The linear addresses of instruction bytes (SDM Vol. 3A §3.2.4, §3.4).
//!
//! The processor fetches byte `i` of the instruction at RIP from offset RIP + i of the code
//! segment, then translates the linear address for an instruction fetch. In 64-bit mode the
//! offset is the linear address, which translation checks for canonicality. In every other mode,
//! real and virtual-8086 mode included, the linear address is CS.base plus the offset, truncated
//! to 32 bits, and a fetch beyond CS.limit faults. `Mem_Fetch`, `Compute_Linear_Address`, and
//! `Is_Segment_Limit_Violation` in Intel's executable SDM preview state the same.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::addr::*;
#[cfg(verus_only)]
use crate::bits::*;

verus! {

/// The code segment register, as the VMCS guest-state area holds it (Vol. 3C §27.4.1).
pub struct CodeSegment {
    pub base: u64,
    /// The limit in bytes, with the granularity flag already applied.
    pub limit: u32,
    /// CS.L: a 64-bit code segment.
    pub long: bool,
    /// CS.D: 32-bit default operand and address sizes.
    pub default_big: bool,
}

/// Whether the processor is in 64-bit mode: IA32_EFER.LMA (bit 10) = 1, CS.L = 1, and CS.D = 0.
pub open spec fn in_64bit_mode(efer: u64, cs: CodeSegment) -> bool {
    bit(efer, 10) && cs.long && !cs.default_big
}

/// The linear address of the instruction byte at offset `offset` of the code segment, or `None`
/// if segmentation may fault the fetch: outside 64-bit mode, when the offset exceeds CS.limit.
/// Some processors don't fault for a flat 4-GByte segment, and fetch from the truncated address;
/// the model doesn't rely on either behavior.
pub open spec fn code_linear_addr(efer: u64, cs: CodeSegment, offset: u64) -> Option<LinearAddr> {
    if in_64bit_mode(efer, cs) {
        Some(offset)
    } else if offset > cs.limit {
        None
    } else {
        Some(((cs.base + offset) % 0x1_0000_0000) as u64)
    }
}

} // verus!
