// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Cross-CPU requests: each CPU's mailbox (`hv_smp::mailbox`) and the NMI that kicks it
//! (docs/architecture/root-partition.md, "The NMI policy").
//!
//! A sender posts a mask of request kinds to the target's mailbox, kicks the target with an NMI,
//! and waits for the target's ack, kicking again whenever a kick seems lost, since NMIs merge. The
//! target serves its mailbox from its NMI handler. Nothing in the NMI handler waits for another
//! CPU or takes a lock, so a CPU that waits in hv, for an ack or a lock, still serves its own
//! mailbox, and two CPUs that send to each other don't deadlock.

use hv_intrinsics::cpu;
use hv_smp::x2apic::Icr;

use crate::apic;
use crate::percpu::{self, PerCpu};

/// The request kinds, one bit each.
pub mod kind {
    /// Nothing to do: the round trip itself is the point.
    pub const PING: u16 = 1 << 0;
    /// The CPU's root vCPU has INIT or SIPI in its latch (`sipi::latch`). Serving it is only the
    /// ack: the CPU applies the latch after the NMI exit that the kick causes, or in its parked
    /// loop, which the kick finds spinning.
    pub const ROOT_SIGNAL: u16 = 1 << 1;
}

/// The TSC ticks after which a sender kicks again: a few milliseconds at the TSC rates of current
/// processors.
const KICK_RETRY_TICKS: u64 = 1 << 24;

/// Posts `kinds` to `cpu`, kicks it, and returns once it has handled them.
pub fn send(cpu: &PerCpu, kinds: u16) {
    let request = cpu.mailbox.post(kinds);
    loop {
        apic::send(Icr::nmi(cpu.apic_id));
        let kicked = cpu::read_tsc();
        while !request.is_acked() {
            if cpu::read_tsc().wrapping_sub(kicked) > KICK_RETRY_TICKS {
                break;
            }
            cpu::pause();
        }
        if request.is_acked() {
            return;
        }
    }
}

/// Serves this CPU's mailbox: takes rounds until one comes back empty. If a service is already
/// running on this CPU, as when an NMI interrupts it, that service takes the new requests.
pub fn serve() {
    let mailbox = &percpu::current().mailbox;
    while let Some(mut service) = mailbox.begin() {
        loop {
            // PING and ROOT_SIGNAL need nothing but the ack.
            let (round, kinds) = service.take();
            service = round.ack();
            if kinds == 0 {
                break;
            }
        }
        service.end();
        // A request whose NMI arrived after the last round, while the service was still running,
        // waits for this check.
        if !mailbox.has_pending() {
            return;
        }
    }
}
