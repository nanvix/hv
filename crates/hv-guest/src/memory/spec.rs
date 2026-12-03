// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The bytes of guest-physical memory.

use hv_hwspec::addr::*;
use vstd::prelude::*;

verus! {

/// The byte at `gpa`. Memory is little-endian: byte k of the 8-byte value at an 8-byte-aligned
/// address is its bits 8k + 7:8k.
pub open spec fn byte_at(mem: PhysMem, gpa: GuestPhysAddr) -> u8 {
    ((mem(gpa & !7u64) >> (((gpa & 7) * 8) as u64)) & 0xff) as u8
}

} // verus!
