// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Processor identification and halting: `cpuid` and `hlt` (SDM Vol. 2).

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
