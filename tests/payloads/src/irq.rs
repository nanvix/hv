// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Interrupts: the fixed IPIs that the ipi case sends, all on one vector, which each CPU counts
//! and acknowledges. Under hv, the root's IPIs go through hv's x2APIC ICR intercept (docs/PLAN.md
//! section 4.3).

use core::sync::atomic::{AtomicU32, Ordering};

use crate::apic;

/// The IPIs' vector, and the APIC's spurious one.
pub const VECTOR: u64 = 0x50;
pub const SPURIOUS: u64 = 0xff;
/// How many x2APIC IDs the counters cover.
const IDS: usize = 256;

static TAKEN: [AtomicU32; IDS] = [const { AtomicU32::new(0) }; IDS];

/// Called by the IDT's handler on an interrupt on [`VECTOR`].
pub fn handle() {
    TAKEN[apic::id() as usize % IDS].fetch_add(1, Ordering::SeqCst);
    apic::eoi();
}

/// How many interrupts on [`VECTOR`] the CPU with the x2APIC ID `id` has taken.
pub fn taken(id: u32) -> u32 {
    TAKEN[id as usize % IDS].load(Ordering::SeqCst)
}
