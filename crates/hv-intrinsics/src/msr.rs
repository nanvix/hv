// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Model-specific registers: `rdmsr` and `wrmsr` (SDM Vol. 4).
//!
//! `rdmsr` is `nomem`: it touches no memory, so the compiler may move memory accesses across a
//! read, and a read's callers mustn't rely on its order relative to them. `wrmsr` isn't `nomem`,
//! so the compiler doesn't move memory accesses across it: a write can change how memory behaves
//! (PAT, the MTRRs, the FS and GS bases) or reach a device, such as an IPI that the x2APIC's ICR
//! sends to a CPU that reads memory that hv wrote before the write.

use core::arch::asm;
use vstd::prelude::*;

verus! {

/// Reads the MSR `msr`.
///
/// # Safety
///
/// The MSR must exist, and reading it must have no side effect that can break memory safety. The
/// compiler may move memory accesses across the read.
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
/// The MSR must exist and accept `value`, and the new configuration must keep the code that runs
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
/// it announces do (SDM Vol. 3A §13.12.3: `mfence`, then `lfence`).
#[verifier::external_body]
pub fn fence()
    opens_invariants none
    no_unwind
{
    // SAFETY: `mfence` and `lfence` only order the processor's memory accesses and instructions.
    unsafe { asm!("mfence", "lfence", options(nostack, preserves_flags)) };
}

/// Writes `value` to the MSR `msr` if the processor takes it, and returns whether it did. A write
/// that the processor refuses with #GP, such as one to an MSR that it doesn't have or one that
/// sets a reserved bit, changes nothing: hv's #GP handler resumes after the `wrmsr`, through the
/// entry that this adds to the `.hv_fixup` table (the fault's address, then the resume address).
///
/// # Safety
///
/// If the processor takes the write, the new configuration must keep the code that runs
/// afterwards sound. The processor must run on hv's IDT, whose #GP handler resumes at the fixups.
#[verifier::external_body]
pub unsafe fn try_write(msr: u32, value: u64) -> bool
    opens_invariants none
    no_unwind
{
    let (low, high) = (value as u32, (value >> 32) as u32);
    let ok: u32;
    // SAFETY: the caller guarantees that the write is sound if the processor takes it, and that
    // a #GP at the `wrmsr` resumes at the label after it, with `ok` still 0.
    unsafe {
        asm!(
            "xor {ok:e}, {ok:e}",
            "2:",
            "wrmsr",
            "mov {ok:e}, 1",
            "3:",
            ".pushsection .hv_fixup, \"a\"",
            ".balign 8",
            ".quad 2b, 3b",
            ".popsection",
            ok = out(reg) ok,
            in("ecx") msr,
            in("eax") low,
            in("edx") high,
            options(nostack),
        );
    }
    ok != 0
}

} // verus!
