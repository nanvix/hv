// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Fetching the bytes of a child's instruction, which the VMM decodes and emulates for MMIO
//! intercepts.

use vstd::prelude::*;

use crate::bits::bit;
use crate::regs::Regs;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The most bytes that an instruction has.
pub const MAX_INSTRUCTION_LEN: usize = 15;

/// The code segment register, as the VMCS guest-state area holds it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CodeSegment {
    pub base: u64,
    /// The limit in bytes, with the granularity flag applied.
    pub limit: u32,
    /// CS.L: a 64-bit code segment.
    pub long: bool,
    /// CS.D: 32-bit default operand and address sizes.
    pub default_big: bool,
}

/// The linear address of byte `i` of the instruction at `rip` in `cs`, or `None` if hv doesn't
/// fetch it: its offset in the code segment wraps around 2^64, or exceeds CS.limit outside
/// 64-bit mode.
pub fn byte_linear_addr(regs: &Regs, cs: &CodeSegment, rip: u64, i: u64) -> (la: Option<u64>)
    requires
        i < MAX_INSTRUCTION_LEN,
    ensures
        la == spec::byte_linear_addr(regs@, cs@, rip, i as int),
{
    if rip > u64::MAX - i {
        return None;
    }
    let offset = rip + i;
    if bit(regs.efer, 10) && cs.long && !cs.default_big {
        Some(offset)
    } else if offset > cs.limit as u64 {
        None
    } else {
        Some(((cs.base as u128 + offset as u128) % 0x1_0000_0000) as u64)
    }
}

} // verus!
