// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Port I/O: `in` and `out` (SDM Vol. 1 §20.4).
//!
//! The accesses aren't `nomem`, so the compiler doesn't move memory accesses across them: a device
//! may read memory that hv wrote before the access.

use core::arch::asm;
use vstd::prelude::*;

verus! {

/// Reads a byte from I/O port `port`.
///
/// # Safety
///
/// Reading the port must have no side effect that can break memory safety: some devices act on a
/// read, for example by starting a DMA transfer into memory that hv uses.
#[verifier::external_body]
pub unsafe fn read_u8(port: u16) -> u8
    opens_invariants none
    no_unwind
{
    let value: u8;
    // SAFETY: the caller guarantees that the read is harmless.
    unsafe { asm!("in al, dx", out("al") value, in("dx") port, options(nostack, preserves_flags)) };
    value
}

/// Reads a doubleword from I/O port `port`.
///
/// # Safety
///
/// Reading the port has no side effect that can break memory safety.
#[verifier::external_body]
pub unsafe fn read_u32(port: u16) -> u32
    opens_invariants none
    no_unwind
{
    let value;
    // SAFETY: the caller guarantees that the read is harmless.
    unsafe { asm!("in eax, dx", out("eax") value, in("dx") port, options(nostack, preserves_flags))
    };
    value
}

/// Reads a word from I/O port `port`.
///
/// # Safety
///
/// Reading the port has no side effect that can break memory safety.
#[verifier::external_body]
pub unsafe fn read_u16(port: u16) -> u16
    opens_invariants none
    no_unwind
{
    let value;
    // SAFETY: the caller guarantees that the read is harmless.
    unsafe { asm!("in ax, dx", out("ax") value, in("dx") port, options(nostack, preserves_flags)) };
    value
}

/// Writes `value` to I/O port `port`.
///
/// # Safety
///
/// The write must have no side effect that can break memory safety, such as a DMA transfer into
/// memory that hv uses.
#[verifier::external_body]
pub unsafe fn write_u8(port: u16, value: u8)
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that the write is harmless.
    unsafe { asm!("out dx, al", in("dx") port, in("al") value, options(nostack, preserves_flags)) };
}

/// Writes the word `value` to I/O port `port`.
///
/// # Safety
///
/// The write must have no side effect that can break memory safety, such as a DMA transfer into
/// memory that hv uses.
#[verifier::external_body]
pub unsafe fn write_u16(port: u16, value: u16)
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that the write is harmless.
    unsafe { asm!("out dx, ax", in("dx") port, in("ax") value, options(nostack, preserves_flags)) };
}

/// Writes the doubleword `value` to I/O port `port`.
///
/// # Safety
///
/// The write must have no side effect that can break memory safety, such as a DMA transfer into
/// memory that hv uses.
#[verifier::external_body]
pub unsafe fn write_u32(port: u16, value: u32)
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that the write is harmless.
    unsafe { asm!("out dx, eax", in("dx") port, in("eax") value, options(nostack, preserves_flags))
    };
}

} // verus!
