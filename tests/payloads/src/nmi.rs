// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! NMIs. The payload counts the NMIs that each CPU takes, and the ones that arrive while that CPU
//! is in its NMI handler still, which NMI blocking must prevent until the handler's IRET. Under
//! hv, the root's NMIs are virtual NMIs that hv injects (docs/PLAN.md section 4.3).

use core::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};

use crate::{apic, button};

/// How many x2APIC IDs the counters cover.
const IDS: usize = 256;

/// A CPU's NMI counters.
struct Counters {
    taken: AtomicU32,
    nested: AtomicU32,
    /// The address that the last NMI interrupted.
    interrupted: AtomicU64,
    /// Whether the CPU runs its NMI handler, up to the exit that the IDT's code clears it in.
    in_handler: AtomicBool,
    /// Whether the next NMI sends this CPU another one, from the handler.
    resend: AtomicBool,
    /// Whether the next NMI has a child's VMM send it another one, from the handler.
    ask: AtomicBool,
}

static COUNTERS: [Counters; IDS] = [const {
    Counters {
        taken: AtomicU32::new(0),
        nested: AtomicU32::new(0),
        interrupted: AtomicU64::new(0),
        in_handler: AtomicBool::new(false),
        resend: AtomicBool::new(false),
        ask: AtomicBool::new(false),
    }
}; IDS];

/// The counters of the CPU with the x2APIC ID `id`.
fn counters(id: u32) -> &'static Counters {
    &COUNTERS[id as usize % IDS]
}

/// Called by the IDT's handler on an NMI, which interrupted the code at `rip`, another NMI's exit
/// if `exiting`. Returns the CPU's in-handler flag, which the IDT's code clears as the handler
/// exits: an NMI that arrives while the flag is set, or during that exit, is nested.
pub fn handle(rip: u64, exiting: bool) -> &'static AtomicBool {
    let id = apic::id();
    let counters = counters(id);
    if counters.in_handler.swap(true, Ordering::SeqCst) || exiting {
        counters.nested.fetch_add(1, Ordering::SeqCst);
    }
    counters.interrupted.store(rip, Ordering::SeqCst);
    counters.taken.fetch_add(1, Ordering::SeqCst);
    if counters.resend.swap(false, Ordering::SeqCst) {
        // SAFETY: an NMI only runs this handler again. A failure shows as a missing NMI.
        let _ = unsafe { apic::send(id, apic::NMI) };
    }
    if counters.ask.swap(false, Ordering::SeqCst) {
        button::nmi_first();
    }
    &counters.in_handler
}

/// The NMIs that the CPU with the x2APIC ID `id` has taken.
pub fn taken(id: u32) -> u32 {
    counter(id).load(Ordering::SeqCst)
}

/// The count of the NMIs that the CPU with the x2APIC ID `id` has taken, for code that polls it.
pub fn counter(id: u32) -> &'static AtomicU32 {
    &counters(id).taken
}

/// The address that the last NMI of the CPU with the x2APIC ID `id` interrupted.
pub fn interrupted(id: u32) -> u64 {
    counters(id).interrupted.load(Ordering::SeqCst)
}

/// The NMIs that arrived while the CPU with the x2APIC ID `id` was in its NMI handler.
pub fn nested(id: u32) -> u32 {
    counters(id).nested.load(Ordering::SeqCst)
}

/// Makes the next NMI of the CPU with the x2APIC ID `id` send it another one, from the handler.
pub fn resend(id: u32) {
    counters(id).resend.store(true, Ordering::SeqCst);
}

/// Makes the next NMI of the CPU with the x2APIC ID `id`, a child's VP, have the VMM send it another
/// one, from the handler, which returns only once the VMM has.
pub fn ask(id: u32) {
    counters(id).ask.store(true, Ordering::SeqCst);
}
