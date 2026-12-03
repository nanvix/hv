// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Processor identification, timing, spin-waiting, and halting: `cpuid`, `rdtsc`, `pause`, and
//! `hlt` (SDM Vol. 2).

use core::arch::asm;
use core::arch::x86_64::__cpuid_count;
use vstd::prelude::*;

verus! {

/// The registers that `cpuid` returns.
pub struct Cpuid {
    pub eax: u32,
    pub ebx: u32,
    pub ecx: u32,
    pub edx: u32,
}

/// Executes `cpuid` with `leaf` in EAX and `subleaf` in ECX.
#[verifier::external_body]
pub fn cpuid(leaf: u32, subleaf: u32) -> Cpuid
    opens_invariants none
    no_unwind
{
    let result = __cpuid_count(leaf, subleaf);
    Cpuid { eax: result.eax, ebx: result.ebx, ecx: result.ecx, edx: result.edx }
}

/// Reads the time-stamp counter. `rdtsc` isn't serializing, so the read may happen before earlier
/// instructions finish.
#[verifier::external_body]
pub fn read_tsc() -> u64
    opens_invariants none
    no_unwind
{
    let (low, high): (u32, u32);
    // SAFETY: `rdtsc` only reads the time-stamp counter, which CR4.TSD = 0 allows at CPL 0.
    unsafe {
        asm!("rdtsc", out("eax") low, out("edx") high, options(nomem, nostack, preserves_flags));
    }
    (u64::from(high) << 32) | u64::from(low)
}

/// Reads the time-stamp counter in program order: after every earlier instruction has executed
/// and every earlier load is globally visible, and before any later instruction starts (SDM Vol.
/// 2B, RDTSC: `lfence` before and after it). It isn't `nomem`, so the compiler doesn't move memory
/// accesses across it either.
#[verifier::external_body]
pub fn read_tsc_ordered() -> u64
    opens_invariants none
    no_unwind
{
    let (low, high): (u32, u32);
    // SAFETY: `lfence` only orders the processor's instructions, and `rdtsc` only reads the
    // time-stamp counter, which CR4.TSD = 0 allows at CPL 0.
    unsafe {
        asm!(
            "lfence",
            "rdtsc",
            "lfence",
            out("eax") low,
            out("edx") high,
            options(nostack, preserves_flags),
        );
    }
    (u64::from(high) << 32) | u64::from(low)
}

/// Tells the processor that it's in a spin-wait loop. That saves power, lets a sibling hardware
/// thread run, avoids the memory-order machine clear when the loop ends, and lets a hypervisor
/// below hv see the spin (pause-loop exiting).
#[verifier::external_body]
pub fn pause()
    opens_invariants none
    no_unwind
{
    // SAFETY: `pause` touches no memory and changes no architectural state.
    unsafe { asm!("pause", options(nomem, nostack, preserves_flags)) };
}

/// Halts the processor until the next interrupt, NMI, SMI, or INIT. It isn't `nomem`, so the
/// compiler doesn't move memory accesses across it: the handler of the event that ends the halt
/// may read what hv stored before it, or store what hv reads after it.
#[verifier::external_body]
pub fn halt()
    opens_invariants none
    no_unwind
{
    // SAFETY: `hlt` only waits; execution continues after the event that ends the halt.
    unsafe { asm!("hlt", options(nostack, preserves_flags)) };
}

} // verus!
