// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! NMIs: the root takes its NMIs through its own IDT. Under hv, they're virtual NMIs that hv
//! injects, and they must keep the processor's NMI blocking (docs/PLAN.md section 4.3).

use core::hint;

use crate::harness::Harness;
use crate::{apic, nmi};

/// How long to wait for an NMI, in polls.
const POLLS: u32 = 10_000_000;

pub fn run(h: &mut Harness) {
    let id = apic::id();
    let before = nmi::taken(id);
    // SAFETY: an NMI only runs the payload's NMI handler.
    let sent = unsafe { apic::send(id, apic::NMI) }.is_ok();
    h.check(
        "a self-NMI reaches the NMI handler",
        sent && arrives(id, before + 1),
    );
    nmi::resend(id);
    // SAFETY: as above.
    let sent = unsafe { apic::send(id, apic::NMI) }.is_ok();
    h.check(
        "an NMI sent from the NMI handler waits for its IRET",
        sent && arrives(id, before + 3) && nmi::nested(id) == 0,
    );
}

/// Whether the CPU with the x2APIC ID `id` has taken `count` NMIs before long, and no more.
fn arrives(id: u32, count: u32) -> bool {
    let reached = (0..POLLS).any(|_| {
        hint::spin_loop();
        nmi::taken(id) >= count
    });
    reached && nmi::taken(id) == count
}
