// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Guest-physical memory, as the walker reads it.

use hv_hwspec::addr::*;
use vstd::prelude::*;

use crate::bits::bit;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// A reader of guest-physical memory: the walker reads paging-structure entries and instruction
/// bytes only through it. A read may fail, for example because the child's EPT doesn't map the
/// address or doesn't permit reads; a hardware walk would then cause an EPT violation.
pub trait GpaReader {
    /// The 8-byte value at each 8-byte-aligned guest-physical address, as reads return it.
    spec fn mem(&self) -> PhysMem;

    /// Whether the 8 bytes at the 8-byte-aligned guest-physical address `gpa` can be read.
    spec fn readable(&self, gpa: GuestPhysAddr) -> bool;

    /// Reads the 8 bytes at `gpa`, which is 8-byte aligned.
    fn read_u64(&self, gpa: GuestPhysAddr) -> (value: Option<u64>)
        requires
            gpa & 7 == 0,
        ensures
            value is Some <==> self.readable(gpa),
            value matches Some(v) ==> v == self.mem()(gpa),
    ;
}

/// Reads the 4-byte value at `gpa`, which is 4-byte aligned, as 32-bit paging reads its entries.
pub fn read_u32<M: GpaReader>(mem: &M, gpa: GuestPhysAddr) -> (value: Option<u64>)
    requires
        gpa & 3 == 0,
    ensures
        value is Some <==> mem.readable(gpa & !7u64),
        value matches Some(v) ==> v == hv_hwspec::paging32::entry32(mem.mem(), gpa),
{
    proof {
        proofs::lemma_word(gpa);
    }
    let word = mem.read_u64(gpa & !7u64)?;
    if bit(gpa, 2) {
        Some(word >> 32)
    } else {
        Some(word & 0xffff_ffff)
    }
}

/// Reads the byte at `gpa`.
pub fn read_u8<M: GpaReader>(mem: &M, gpa: GuestPhysAddr) -> (value: Option<u8>)
    ensures
        value is Some <==> mem.readable(gpa & !7u64),
        value matches Some(b) ==> b == spec::byte_at(mem.mem(), gpa),
{
    proof {
        proofs::lemma_word(gpa);
    }
    let word = mem.read_u64(gpa & !7u64)?;
    Some(((word >> ((gpa & 7) * 8)) & 0xff) as u8)
}

} // verus!
