// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The debug-address registers DR0 to DR3 and the debug-status register DR6 (SDM Vol. 3B
//! §20.2.1 and §20.2.3). No VM transition loads or saves them, so hv switches them between its
//! guests in software. DR7 is a VMCS field, and a VM exit sets it to 400H (SDM Vol. 3C §30.5.1),
//! which enables no breakpoint: the guests' addresses in DR0 to DR3 arm nothing while hv runs.

use core::arch::asm;
use vstd::prelude::*;

verus! {

/// Reads debug-address register DR`n`.
#[verifier::external_body]
pub fn read_dr(n: u8) -> u64
    requires
        n < 4,
    opens_invariants none
    no_unwind
{
    let value;
    // SAFETY: reading a debug register has no side effects.
    unsafe {
        match n {
            0 => asm!("mov {}, dr0", out(reg) value, options(nomem, nostack, preserves_flags)),
            1 => asm!("mov {}, dr1", out(reg) value, options(nomem, nostack, preserves_flags)),
            2 => asm!("mov {}, dr2", out(reg) value, options(nomem, nostack, preserves_flags)),
            _ => asm!("mov {}, dr3", out(reg) value, options(nomem, nostack, preserves_flags)),
        }
    }
    value
}

/// Writes `value` to debug-address register DR`n`. Any 64-bit value goes: the processor doesn't
/// check that it's canonical, and a breakpoint at an address that isn't never matches.
#[verifier::external_body]
pub fn write_dr(n: u8, value: u64)
    requires
        n < 4,
    opens_invariants none
    no_unwind
{
    // SAFETY: a debug-address register holds an address that a breakpoint matches, and arms
    // nothing unless DR7 enables it; the write touches no memory.
    unsafe {
        match n {
            0 => asm!("mov dr0, {}", in(reg) value, options(nomem, nostack, preserves_flags)),
            1 => asm!("mov dr1, {}", in(reg) value, options(nomem, nostack, preserves_flags)),
            2 => asm!("mov dr2, {}", in(reg) value, options(nomem, nostack, preserves_flags)),
            _ => asm!("mov dr3, {}", in(reg) value, options(nomem, nostack, preserves_flags)),
        }
    }
}

/// Reads DR6. Its bits 63:32 are reserved and read as 0.
#[verifier::external_body]
pub fn read_dr6() -> (value: u64)
    ensures
        value >> 32 == 0,
    opens_invariants none
    no_unwind
{
    let value: u64;
    // SAFETY: reading DR6 has no side effects.
    unsafe { asm!("mov {}, dr6", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// Writes `value` to DR6, whose bits 63:32 are reserved: setting one raises #GP.
#[verifier::external_body]
pub fn write_dr6(value: u64)
    requires
        value >> 32 == 0,
    opens_invariants none
    no_unwind
{
    // SAFETY: DR6 only reports debug conditions, and the write touches no memory.
    unsafe { asm!("mov dr6, {}", in(reg) value, options(nomem, nostack, preserves_flags)) };
}

} // verus!
