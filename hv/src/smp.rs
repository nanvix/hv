// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Cross-CPU requests: each CPU's mailbox (`hv_smp::mailbox`) and the NMI that kicks it
//! (docs/architecture/root-partition.md, "The NMI policy").
//!
//! A sender posts a mask of request kinds to the target's mailbox, kicks the target with an NMI,
//! and waits for the target's ack, kicking again whenever a kick seems lost. The target serves its
//! mailbox when it takes the NMI. Nothing in the NMI handler takes a lock, or waits for another CPU
//! but one: the CPU that makes an access of the root's to the SMI command port (`smi`), which itself
//! waits for nothing but NMIs. So a CPU that waits in hv, for an ack or a lock, still serves its own
//! mailbox, and two CPUs that send to each other don't deadlock.
//!
//! NMIs merge and carry no vector, and the mailbox alone can't tell a kick from the root's NMIs: a
//! kick whose request an earlier round already took finds nothing pending. Each CPU's `kick` flag
//! tells them apart. A sender sets it before it sends a kick, and sends one only if the flag was
//! clear, so at most one kick is in flight to a CPU; the CPU consumes the flag when it takes an
//! NMI. Each flag that a sender sets is consumed by one NMI, so no more NMIs find the flag clear
//! than the platform and the root sent, and those go to the root. One of theirs that the processor
//! merges with a kick is lost, at most one per kick.

use core::sync::atomic::{Ordering, compiler_fence};

use hv_intrinsics::cpu;
use hv_shootdown::partition::Kick;
use hv_smp::x2apic::Icr;

use crate::apic;
use crate::percpu::{self, PerCpu};
use crate::{root, smi};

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

/// Kicks `cpu`: it takes an NMI soon, recognizes it as a kick, and serves its mailbox. If a kick
/// is already in flight to it, that one does.
pub fn kick(cpu: &PerCpu) {
    // Once this CPU has set the flag, others count on its NMI, and send `cpu` none. So its own NMI
    // handler mustn't wait before it has sent that NMI: the CPU that it would wait for (`smi`) may
    // itself wait for `cpu`. A kick in the NMI handler may have interrupted another one.
    let me = percpu::current();
    let outer = me.kicking.load(Ordering::Relaxed);
    me.kicking.store(true, Ordering::Relaxed);
    send_nmi(cpu);
    me.kicking.store(outer, Ordering::Relaxed);
    compiler_fence(Ordering::SeqCst);
    // An NMI may have come meanwhile that was to have this CPU wait: it takes another one now.
    if !outer && smi::asks_to_wait(me) {
        send_nmi(me);
    }
}

/// Sets `cpu`'s kick flag, and sends it an NMI if the flag was clear.
fn send_nmi(cpu: &PerCpu) {
    // The swap orders the caller's earlier stores, such as a post, before the CPU's consuming
    // swap, so the service that follows sees them.
    if !cpu.kick.swap(true, Ordering::AcqRel) {
        apic::send(Icr::nmi(cpu.apic_id));
    }
}

/// Has the VP's run on the observed CPU plan again, even if it is between planning and entry: the
/// VP exits, or the closed gate holds its entry back. The run then goes on, or ends
/// (`hv_vp::child::run`). A stale index may do so to a later run; it never chooses a guest
/// interrupt recipient.
pub(crate) struct VpKicks;

impl Kick for VpKicks {
    fn kick(&self, cpu: usize) {
        let target = &percpu::cpus()[cpu];
        root::recall(target);
        kick(target);
    }
}

/// Posts `kinds` to `cpu`, kicks it, and returns once it has handled them.
pub fn send(cpu: &PerCpu, kinds: u16) {
    let request = cpu.mailbox.post(kinds);
    loop {
        kick(cpu);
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

/// Consumes this CPU's kick flag, for an NMI that it took, and returns whether a kick explains the
/// NMI; one that doesn't is the root's or the platform's. hv's NMI handler calls it, and so will
/// the NMI exits of the partitions that the CPU runs, each then serving the mailbox (`serve`):
/// once for each NMI, and never otherwise, or the flag would no longer count kicks. The swap makes
/// what the kicker stored before the kick, such as a post or the watchdog's request to report,
/// visible to what this CPU reads after it, whether the kick sent this NMI or found one in flight.
pub fn take_kick() -> bool {
    percpu::current().kick.swap(false, Ordering::AcqRel)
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
