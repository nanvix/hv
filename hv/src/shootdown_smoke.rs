// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A test of hv's side of the EPT invalidation protocol (feature `test-shootdown`;
//! tests/scenarios/shootdown-smoke.toml). The root's APs enter the root's partition, as a root
//! exit leaves them, and wait in hv on a lock that the bootstrap processor holds, as on the
//! partition table's. The bootstrap processor starts the protocol, as the partition table will,
//! bumps the root's EPT generation, and waits for every CPU that runs the root: the waiting APs
//! ack from their NMI handlers, and it serves itself. Then it creates a partition and retires it,
//! and the retirement's purge round reaches every CPU, the parked SMT siblings included. Under
//! VMX, each CPU that runs the root checks that its processor takes INVEPT of the root's context
//! alone, as its flushes of the root ask, rather than falling back to every context.

use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use hv_intrinsics::cpu;
use hv_partition::ports::Shootdown;
use hv_smp::lock::{TicketLock, Unconstrained};
use hv_virt::flush::check_slot;
use hv_vp::shootdown::ROOT;
use vstd::prelude::Ghost;

use crate::log::{error, info};
use crate::percpu::{self, PerCpu, Role};
use crate::{shootdown, stop, svm};

/// The nested root that the test's CPUs enter the root's partition with, which stands for the
/// root's identity tables: the test builds none, and INVEPT reads only the root's address.
const TABLES: u64 = 0x1000;

/// The lock that the APs wait on, which the bootstrap processor holds meanwhile.
static LOCK: TicketLock<(), Unconstrained> = TicketLock::new(());

/// The bootstrap processor started the protocol and holds the lock.
static GO: AtomicBool = AtomicBool::new(false);

/// The APs that entered the root's partition and wait for the lock.
static WAITING: AtomicUsize = AtomicUsize::new(0);

/// The APs whose processor took INVEPT of the root's context alone.
static SINGLE: AtomicUsize = AtomicUsize::new(0);

/// An AP's part, once it's online and before it runs its root vCPU.
pub fn ap(cpu: &PerCpu) {
    if cpu.role != Role::Root {
        return;
    }
    while !GO.load(Ordering::Acquire) {
        cpu::pause();
    }
    if shootdown::enter(ROOT, TABLES, &mut check_slot(Ghost::assume_new())).is_none() {
        stop::fatal(|| error!("shootdown: CPU {}: the root is closed", cpu.index));
    }
    if one_context() {
        SINGLE.fetch_add(1, Ordering::AcqRel);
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
    if shootdown::enter(ROOT, TABLES, &mut check_slot(Ghost::assume_new())).is_none() {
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
    if svm::shared().is_none() {
        let single = SINGLE.load(Ordering::Acquire) + usize::from(one_context());
        info!(
            "shootdown: {single} of {} CPUs took INVEPT of the root's context alone",
            aps + 1
        );
    }
    generations.create(1);
    generations.retire(1);
    info!("shootdown: every CPU purged its TLB for a retirement");
    guard.unlock();
}

/// Whether this CPU's processor takes INVEPT of the root's context alone, as the CPU's flushes of
/// the root ask (`shootdown::invept_root`), under VMX: SVM has no INVEPT.
fn one_context() -> bool {
    svm::shared().is_none() && shootdown::invept_root(TABLES)
}
