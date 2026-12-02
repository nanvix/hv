// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Test hooks, which scenarios build hv with as cargo features: each one raises an exception on
//! purpose, so that a scenario checks hv's exception path end to end; takes VT-d over again, so
//! that a scenario checks the path that takes it over from firmware; or aims a device's DMA at
//! hv's memory, so that a scenario checks that VT-d stops it.

#[cfg(any(feature = "test-ud", feature = "test-pf"))]
use core::arch::asm;

#[cfg(feature = "test-dma")]
pub mod dma;
#[cfg(feature = "test-takeover")]
pub mod takeover;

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
