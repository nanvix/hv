// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Processor identification, spin-waiting, and halting: `cpuid`, `pause`, and `hlt` (SDM Vol. 2).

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

/// Halts the processor until the next interrupt, NMI, SMI, or INIT.
#[verifier::external_body]
pub fn halt()
    opens_invariants none
    no_unwind
{
    // SAFETY: `hlt` touches no memory; execution continues after the event that ends the halt.
    unsafe { asm!("hlt", options(nomem, nostack, preserves_flags)) };
}

} // verus!
