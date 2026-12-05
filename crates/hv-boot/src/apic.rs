// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The bootstrap processor's local APIC (SDM Vol. 3A §13.12). hv drives each CPU's local APIC in
//! x2APIC mode, so it stops on a processor that has no x2APIC. `check_x2apic` decides that, for hv
//! and for the tools that predict hv's refusals off the machine, and [`NoX2apic`] says it in the
//! words of hv's log.

use core::fmt;

use vstd::prelude::*;

#[cfg(test)]
mod tests;

verus! {

/// CPUID.01H:ECX\[21\]: the processor supports x2APIC mode.
pub const CPUID_X2APIC: u32 = 1 << 21;

/// Why hv stops: the processor has no x2APIC.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoX2apic;

/// Checks that the processor whose CPUID.01H:ECX is `leaf1_ecx` has an x2APIC.
pub fn check_x2apic(leaf1_ecx: u32) -> (r: Result<(), NoX2apic>)
    ensures
        r is Ok <==> leaf1_ecx & CPUID_X2APIC != 0,
{
    if leaf1_ecx & CPUID_X2APIC != 0 {
        Ok(())
    } else {
        Err(NoX2apic)
    }
}

/// The line that hv logs when it stops on a processor without an x2APIC, after `hv: error: `.
/// Verus has no model of `core::fmt`, so it skips this (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for NoX2apic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the processor has no x2APIC")
    }
}

} // verus!
