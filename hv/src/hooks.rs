// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Test hooks, which scenarios build hv with as cargo features: each one raises an exception on
//! purpose, so that a scenario checks hv's exception path end to end.

use core::arch::asm;

/// Raises #UD.
#[cfg(feature = "test-ud")]
pub fn raise_undefined_opcode() {
    // SAFETY: `ud2` raises #UD, whose handler reports it and stops hv.
    unsafe { asm!("ud2", options(nomem, nostack)) };
}

/// Raises #PF by reading `address`, which no page table maps.
#[cfg(feature = "test-pf")]
pub fn raise_page_fault(address: u64) {
    // SAFETY: the read faults, and the #PF handler reports it and stops hv.
    unsafe { asm!("mov {0}, [{0}]", inout(reg) address => _, options(readonly, nostack)) };
}
