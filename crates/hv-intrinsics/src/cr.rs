// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The control registers CR0, CR2, CR3, and CR4 (SDM Vol. 3A §2.5).

use core::arch::asm;
use vstd::prelude::*;

verus! {

/// Reads CR0.
#[verifier::external_body]
pub fn read_cr0() -> u64
    opens_invariants none
    no_unwind
{
    let value;
    // SAFETY: reading CR0 has no side effects.
    unsafe { asm!("mov {}, cr0", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// Writes `value` to CR0.
///
/// # Safety
///
/// `value` keeps protected mode, paging, and caching configured as the code that runs afterwards
/// relies on.
#[verifier::external_body]
pub unsafe fn write_cr0(value: u64)
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that the new configuration is sound.
    unsafe { asm!("mov cr0, {}", in(reg) value, options(nostack, preserves_flags)) };
}

/// Reads CR2: the linear address of the last page fault.
#[verifier::external_body]
pub fn read_cr2() -> u64
    opens_invariants none
    no_unwind
{
    let value;
    // SAFETY: reading CR2 has no side effects.
    unsafe { asm!("mov {}, cr2", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// Writes `value` to CR2, which only reports page faults. No VM transition loads or saves CR2, so
/// hv switches it between its guests in software.
#[verifier::external_body]
pub fn write_cr2(value: u64)
    opens_invariants none
    no_unwind
{
    // SAFETY: CR2 holds what the next read returns until a page fault replaces it; the write
    // configures nothing and touches no memory.
    unsafe { asm!("mov cr2, {}", in(reg) value, options(nomem, nostack, preserves_flags)) };
}

/// Reads CR3.
#[verifier::external_body]
pub fn read_cr3() -> u64
    opens_invariants none
    no_unwind
{
    let value;
    // SAFETY: reading CR3 has no side effects.
    unsafe { asm!("mov {}, cr3", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// Writes `value` to CR3, which switches to the paging structures that it locates. Which TLB
/// entries the write invalidates depends on CR4.PCIDE (SDM Vol. 3A §5.10.4.1): with PCIDE = 0,
/// those of PCID 0 that aren't global; with PCIDE = 1, those of the PCID in bits 11:0 that aren't
/// global, unless bit 63 is set, in which case none.
///
/// # Safety
///
/// The paging structures stay in place while CR3 locates them, and they map the code, stack, and
/// data that run and are used afterwards at the addresses that the code expects. Any translation
/// that the write leaves in the TLB still holds for the code that runs afterwards, or the caller
/// invalidates it.
#[verifier::external_body]
pub unsafe fn write_cr3(value: u64)
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that the new address space is sound.
    unsafe { asm!("mov cr3, {}", in(reg) value, options(nostack, preserves_flags)) };
}

/// Reads CR4.
#[verifier::external_body]
pub fn read_cr4() -> u64
    opens_invariants none
    no_unwind
{
    let value;
    // SAFETY: reading CR4 has no side effects.
    unsafe { asm!("mov {}, cr4", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// Writes `value` to CR4.
///
/// # Safety
///
/// The processor supports every feature that `value` enables, and the new configuration keeps the
/// code that runs afterwards sound.
#[verifier::external_body]
pub unsafe fn write_cr4(value: u64)
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that the new configuration is sound.
    unsafe { asm!("mov cr4, {}", in(reg) value, options(nostack, preserves_flags)) };
}

} // verus!
