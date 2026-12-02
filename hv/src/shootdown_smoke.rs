// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A test of hv's side of the EPT invalidation protocol (feature `test-shootdown`;
//! tests/scenarios/shootdown-smoke.toml). The root's APs enter the root's partition, as a root
//! exit leaves them, and wait in hv on a lock that the bootstrap processor holds, as on the
//! partition table's. The bootstrap processor starts the protocol, as the partition table will,
//! bumps the root's EPT generation, and waits for every CPU that runs the root: the waiting APs
//! ack from their NMI handlers, and it serves itself. Then it creates a partition and retires it,
//! and the retirement's purge round reaches every CPU, the parked SMT siblings included.

use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use hv_intrinsics::cpu;
use hv_partition::ports::Shootdown;
use hv_smp::lock::{TicketLock, Unconstrained};
use hv_vp::shootdown::ROOT;

use crate::log::{error, info};
use crate::percpu::{self, PerCpu, Role};
use crate::{shootdown, stop};

/// The lock that the APs wait on, which the bootstrap processor holds meanwhile.
static LOCK: TicketLock<(), Unconstrained> = TicketLock::new(());

/// The bootstrap processor started the protocol and holds the lock.
static GO: AtomicBool = AtomicBool::new(false);

/// The APs that entered the root's partition and wait for the lock.
static WAITING: AtomicUsize = AtomicUsize::new(0);

/// An AP's part, once it's online and before it runs its root vCPU.
pub fn ap(cpu: &PerCpu) {
    if cpu.role != Role::Root {
        return;
    }
    while !GO.load(Ordering::Acquire) {
        cpu::pause();
    }
    if !shootdown::enter(ROOT) {
        stop::fatal(|| error!("shootdown: CPU {}: the root is closed", cpu.index));
    }
    WAITING.fetch_add(1, Ordering::AcqRel);
    LOCK.lock().unlock();
}

/// The bootstrap processor's part, once the APs are online and before the root runs.
pub fn run() {
    let Some(mut generations) = shootdown::start(4) else {
        stop::fatal(|| error!("shootdown: the protocol started already"));
    };
    let guard = LOCK.lock();
    GO.store(true, Ordering::Release);
    if !shootdown::enter(ROOT) {
        stop::fatal(|| error!("shootdown: the root is closed"));
    }
    let aps = percpu::cpus()
        .iter()
        .skip(1)
        .filter(|cpu| cpu.role == Role::Root && cpu.online.load(Ordering::Acquire))
        .count();
    while WAITING.load(Ordering::Acquire) < aps {
        cpu::pause();
    }
    generations.bump(ROOT);
    generations.wait(ROOT);
    info!("shootdown: the root's unmap acked, with {aps} APs waiting in hv");
    generations.create(1);
    generations.retire(1);
    info!("shootdown: every CPU purged its TLB for a retirement");
    guard.unlock();
}
