// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Starting the APs (docs/architecture/boot.md). The bootstrap processor starts each listed AP in
//! turn with INIT, a start-up IPI, and another one (SDM Vol. 3A §11.4.4.1), through the trampoline,
//! and waits for it to come online. Every AP, SMT siblings included, sets itself up with machine
//! checks enabled where the processor has them, since the trampoline takes CR4 over from the
//! bootstrap processor: a broadcast machine check that finds CR4.MCE clear on any thread shuts the
//! machine down. One whose SMRR isn't the bootstrap processor's stays offline (`locks`). Then it
//! parks. If one stays offline, for whatever reason, hv refuses to start (`check_cpus`), so each
//! that runs a root vCPU runs `root::run`, and no processor stays outside hv.
//!
//! An AP claims its start once it has left the trampoline, and the bootstrap processor gives up on
//! an AP that doesn't claim it in time, with the same atomic exchange. So exactly one of them
//! wins: either the AP runs, or it gets INIT, which stops it before the next AP reuses the
//! trampoline. An AP enters VMX root operation, or enables SVM, before it comes online.

use core::sync::atomic::{AtomicU32, Ordering};

use hv_intrinsics::cpu;
use hv_smp::x2apic::Icr;

use crate::backend::{self, Svm, Vmx};
#[cfg(feature = "test-child")]
use crate::child_smoke;
use crate::percpu::{self, PerCpu, Role};
#[cfg(feature = "test-shootdown")]
use crate::shootdown_smoke;
#[cfg(feature = "test-svm")]
use crate::svm_guest;
use crate::trampoline::Trampoline;
#[cfg(feature = "test-vmx")]
use crate::vmx_smoke;
use crate::{apic, idt, locks, mitigation, paging, root, sipi, stacks, svm, tsc, vmx};

/// The delays after INIT and after each start-up IPI (SDM Vol. 3A §11.4.4.1), and how long an AP
/// gets to claim its start, in microseconds.
const INIT_DELAY_US: u64 = 10_000;
const STARTUP_DELAY_US: u64 = 200;
const CLAIM_TIMEOUT_US: u64 = 1_000_000;

/// How long an AP that claimed its start gets to set itself up and come online, in microseconds.
/// On hardware an AP's setup takes milliseconds at most, so this bound only matters for one that
/// started and then hung, which stays offline either way: the bootstrap processor just waits
/// longer before it goes on. An emulator such as QEMU's TCG on a busy host runs that setup far
/// slower, and one second left some APs behind.
const ONLINE_TIMEOUT_US: u64 = 10_000_000;

/// The index of the AP that is starting, until it claims its start or the bootstrap processor
/// gives up on it.
static STARTING: AtomicU32 = AtomicU32::new(NONE);
const NONE: u32 = u32::MAX;

/// Starts the listed APs through `trampoline`, one at a time, each on its own stack. Each one that
/// comes online sets its `online` flag.
///
/// # Safety
///
/// The bootstrap processor calls this once, after it listed the CPUs and set itself up, and the
/// startup page tables that the trampoline gives the APs, which map the CPUs' stacks, stay in
/// place, mapping what they map now, until every AP has moved onto hv's page tables or got INIT.
pub unsafe fn start(trampoline: &Trampoline) {
    for cpu in percpu::cpus().iter().skip(1) {
        // SAFETY: the previous AP left the trampoline or got INIT, so none runs it, and
        // `stacks::top` gives the page-aligned top of this AP's own stack, in hv's stack region,
        // which the startup tables reach through the upper half that they share.
        unsafe { trampoline.prepare(ap_main, cpu, stacks::top(cpu.index)) };
        STARTING.store(cpu.index, Ordering::Relaxed);
        apic::send(Icr::init(cpu.apic_id));
        tsc::delay(INIT_DELAY_US);
        for _ in 0..2 {
            apic::send(Icr::startup(cpu.apic_id, trampoline.vector()));
            tsc::delay(STARTUP_DELAY_US);
        }
        let claimed = || STARTING.load(Ordering::Acquire) != cpu.index;
        if !tsc::wait(CLAIM_TIMEOUT_US, claimed) && settle(cpu.index) {
            apic::send(Icr::init(cpu.apic_id));
            tsc::delay(INIT_DELAY_US);
        } else {
            tsc::wait(ONLINE_TIMEOUT_US, || cpu.online.load(Ordering::Acquire));
        }
    }
}

/// Settles the start of the AP whose index is `index`, unless it's settled already: the AP
/// settles it once it has left the trampoline, and the bootstrap processor when it gives up on
/// the AP. Returns whether this call settled it.
fn settle(index: u32) -> bool {
    STARTING
        .compare_exchange(index, NONE, Ordering::AcqRel, Ordering::Acquire)
        .is_ok()
}

/// An AP's entry from the trampoline: it claims its start, moves onto hv's page tables, whose root
/// is `root`, sets itself up, comes online, and parks. Until it moves, the startup page tables map
/// only hv's image and the direct map. A CPU that runs a root vCPU runs it instead of parking
/// (`root::run`), and the vCPU waits for the root to start it.
extern "C" fn ap_main(cpu: &'static PerCpu, root: u64) -> ! {
    if !settle(cpu.index) {
        // The bootstrap processor gave up on this AP, and its INIT is on the way.
        park();
    }
    paging::enter(root);
    // SAFETY: the bootstrap processor listed `cpu` for this AP, which starts only once, and hv's
    // page tables map its stacks for good.
    unsafe { percpu::install(cpu, stacks::ist(cpu.index)) };
    // SAFETY: the bootstrap processor built the IDT, and `install` loaded this CPU's TSS.
    unsafe { idt::load() };
    // An AP whose SMRR isn't the bootstrap processor's stays offline, and hv refuses to start
    // (`locks::check_cpus`).
    if !locks::check_cpu(cpu.index) {
        park();
    }
    // The bootstrap processor checked that the processor has an x2APIC.
    if apic::enable().is_ok() {
        sipi::check_ldr(cpu);
        // VMX only where the bootstrap processor didn't pick SVM, as it does itself.
        if !backend::svm_root() {
            // SAFETY: this is the CPU's own data, it isn't online yet, it has moved onto hv's page
            // tables, which it keeps, it loaded hv's IDT, and the bootstrap processor recorded where
            // hv's image is before it started the APs.
            unsafe { vmx::start(cpu) };
        }
        // SAFETY: as for `vmx::start`.
        unsafe { svm::start(cpu) };
        #[cfg(feature = "test-vmx")]
        // SAFETY: this is the CPU's own data, and it isn't online yet.
        unsafe {
            vmx_smoke::run(cpu)
        };
        mitigation::enumerate(cpu);
        mitigation::settle(cpu);
        #[cfg(feature = "test-svm")]
        // SAFETY: this is the CPU's own data, after `svm::start`, and it isn't online yet.
        unsafe {
            svm_guest::run(cpu)
        };
        #[cfg(feature = "test-child")]
        // Under SVM, the bootstrap processor makes the child smoke test's dispatches alone, once
        // the mitigations are shared, after this CPU comes online.
        if !backend::svm_root() {
            // SAFETY: this is the CPU's own data, and it isn't online yet, so nothing else holds
            // its VMX state.
            unsafe { child_smoke::migrate::<Vmx>(cpu) };
        }
        cpu.online.store(true, Ordering::Release);
        #[cfg(feature = "test-shootdown")]
        shootdown_smoke::ap(cpu);
        #[cfg(feature = "test-hang")]
        crate::hooks::hang(cpu);
        if cpu.role == Role::Root {
            // The bootstrap processor's pick, whatever this CPU's CPUID says, so that the CPU finds
            // the root's shared state published, and the backend turns it away if it can't run it.
            if backend::svm_root() {
                root::run::<Svm>(cpu, None);
            } else {
                root::run::<Vmx>(cpu, None);
            }
        }
    }
    park()
}

/// Parks this CPU in hv for good. It only serves its mailbox, from the NMIs that kick it.
fn park() -> ! {
    loop {
        cpu::halt();
    }
}
