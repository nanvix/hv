// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Interrupts: the fixed IPIs that the ipi case sends, all on one vector, which each CPU counts
//! and acknowledges. Under hv, the root's IPIs go through hv's x2APIC ICR intercept (docs/PLAN.md
//! section 4.3).

use core::sync::atomic::{AtomicU32, Ordering};

use crate::apic;

/// The IPIs' vector, that of a child's level-triggered interrupt, and the APIC's spurious one.
pub const VECTOR: u64 = 0x50;
pub const LEVEL: u64 = 0x60;
pub const SPURIOUS: u64 = 0xff;
/// How many x2APIC IDs the counters cover. The ipi case skips machines with greater ones, which hv
/// doesn't give its root: it requires root x2APIC IDs below 255.
pub const IDS: u32 = 256;

static TAKEN: [AtomicU32; IDS as usize] = [const { AtomicU32::new(0) }; IDS as usize];

/// Called by the IDT's handler on an interrupt on [`VECTOR`].
pub fn handle() {
    if let Some(taken) = TAKEN.get(apic::id() as usize) {
        taken.fetch_add(1, Ordering::SeqCst);
    }
    apic::eoi();
}

/// The interrupts on [`LEVEL`], which only a child takes, on one of its CPUs.
static LEVELS: AtomicU32 = AtomicU32::new(0);

/// Called by the IDT's handler on an interrupt on [`LEVEL`]. The vmm_level case signals its EOI.
pub fn handle_level() {
    LEVELS.fetch_add(1, Ordering::SeqCst);
}

/// How many interrupts on [`LEVEL`] came.
pub fn levels() -> u32 {
    LEVELS.load(Ordering::SeqCst)
}

/// How many interrupts on [`VECTOR`] the CPU with the x2APIC ID `id` has taken, or 0 if the
/// counters don't cover it.
pub fn taken(id: u32) -> u32 {
    TAKEN
        .get(id as usize)
        .map_or(0, |taken| taken.load(Ordering::SeqCst))
}
