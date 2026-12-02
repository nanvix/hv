// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Model-specific registers: `rdmsr` and `wrmsr` (SDM Vol. 4).

use core::arch::asm;
use vstd::prelude::*;

verus! {

/// Reads the MSR `msr`.
///
/// # Safety
///
/// The MSR exists, and reading it has no side effect that can break memory safety.
#[verifier::external_body]
pub unsafe fn read(msr: u32) -> u64
    opens_invariants none
    no_unwind
{
    let (low, high): (u32, u32);
    // SAFETY: the caller guarantees that the MSR exists and that reading it is harmless.
    unsafe {
        asm!(
            "rdmsr",
            in("ecx") msr,
            out("eax") low,
            out("edx") high,
            options(nomem, nostack, preserves_flags),
        );
    }
    (u64::from(high) << 32) | u64::from(low)
}

/// Writes `value` to the MSR `msr`.
///
/// # Safety
///
/// The MSR exists and accepts `value`, and the new configuration keeps the code that runs
/// afterwards sound.
#[verifier::external_body]
pub unsafe fn write(msr: u32, value: u64)
    opens_invariants none
    no_unwind
{
    let (low, high) = (value as u32, (value >> 32) as u32);
    // SAFETY: the caller guarantees that the write is sound.
    unsafe {
        asm!(
            "wrmsr",
            in("ecx") msr,
            in("eax") low,
            in("edx") high,
            options(nostack, preserves_flags),
        );
    }
}

/// Makes every earlier store globally visible before a later `wrmsr` runs. A `wrmsr` to an x2APIC
/// register isn't serializing, so without this an IPI may reach its target before the stores that
/// it announces do (SDM Vol. 3A §11.12.3: `mfence`, then `lfence`).
#[verifier::external_body]
pub fn fence()
    opens_invariants none
    no_unwind
{
    // SAFETY: `mfence` and `lfence` only order the processor's memory accesses and instructions.
    unsafe { asm!("mfence", "lfence", options(nostack, preserves_flags)) };
}

} // verus!
