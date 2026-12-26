// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Starting the APs (docs/architecture/boot.md, "Starting hv's CPUs"), with the SDM's INIT and two
//! start-up IPIs (Vol. 3A §11.4.4.1). The INIT goes to every other processor at once, before the
//! IOMMUs let devices reach the root's memory, where the firmware left these processors in a loop
//! (`init_others`). Later, the bootstrap processor starts each listed AP in turn, through the
//! trampoline, and waits for it to come online.
//!
//! Every AP, SMT siblings included, sets itself up with machine checks enabled where the processor
//! has them, since the trampoline takes CR4 over from the bootstrap processor: a broadcast machine
//! check that finds CR4.MCE clear on any thread shuts the machine down. It enters VMX root
//! operation, or enables SVM, before it comes online. Then it parks.
//!
//! If one stays offline, for whatever reason, such as an SMRR other than the bootstrap processor's
//! (`locks`), hv refuses to start (`check_cpus`). So each that runs a root vCPU runs `root::run`, no
//! processor stays outside hv, and no AP reuses the trampoline while another may be in it.

use core::sync::atomic::Ordering;

use hv_intrinsics::cpu;
use hv_smp::startup::{self, InitSent};
use hv_smp::x2apic::Icr;

use crate::backend::{self, Svm, Vmx};
#[cfg(feature = "test-child")]
use crate::child_smoke;
use crate::log::error;
use crate::percpu::{self, PerCpu, Role};
#[cfg(feature = "test-shootdown")]
use crate::shootdown_smoke;
#[cfg(feature = "test-svm")]
use crate::svm_guest;
use crate::trampoline::Trampoline;
#[cfg(feature = "test-vmx")]
use crate::vmx_smoke;
use crate::{apic, idt, locks, mitigation, paging, root, sipi, stacks, svm, tsc, vmx};

/// The delays after INIT and after each start-up IPI (SDM Vol. 3A §11.4.4.1), in microseconds.
const INIT_DELAY_US: u64 = 10_000;
const STARTUP_DELAY_US: u64 = 200;

/// How long an AP gets to come online, in microseconds. On hardware its setup takes milliseconds,
/// but an SMI that waited for its start comes first, and firmware may take two seconds for it
/// (docs/architecture/boot.md, "Starting hv's CPUs"). An emulator such as QEMU's TCG on a busy host
/// runs the setup far slower, too: one second left some APs behind.
const ONLINE_TIMEOUT_US: u64 = 10_000_000;

/// Sends every other processor an INIT, listed or not, and gives it the time to take it (SDM Vol.
/// 3A §11.4.4.1): it leaves the firmware's loop, and waits for a start-up IPI. The loop is in the
/// root's memory, which a device could still write once the IOMMUs keep it out of hv's, so they
/// come up only afterwards. The bootstrap processor calls this once, with its x2APIC enabled and
/// the TSC calibrated.
pub fn init_others() -> InitSent {
    let sent = startup::init_others(apic::send);
    tsc::delay(INIT_DELAY_US);
    sent
}

/// Starts the listed APs through `trampoline`, one at a time, each on its own stack, once
/// `init_others` has `sent` its INIT. Each one that comes online sets its `online` flag. If one
/// doesn't in time, it may still be in the trampoline, so this starts no other: `check_cpus` then
/// stops hv.
///
/// # Safety
///
/// The bootstrap processor calls this once, after it listed the CPUs and set itself up, and the
/// startup page tables that the trampoline gives the APs, which map the CPUs' stacks, stay in
/// place, mapping what they map now, until every AP has moved onto hv's page tables.
pub unsafe fn start(trampoline: &Trampoline, sent: InitSent) {
    for cpu in percpu::cpus().iter().skip(1) {
        // SAFETY: every AP before this one is online, so none runs the trampoline, and
        // `stacks::top` gives the page-aligned top of this AP's own stack, in hv's stack region,
        // which the startup tables reach through the upper half that they share.
        unsafe { trampoline.prepare(ap_main, cpu, stacks::top(cpu.index)) };
        for _ in 0..2 {
            apic::send(Icr::startup(sent, cpu.apic_id, trampoline.vector()));
            tsc::delay(STARTUP_DELAY_US);
        }
        if !tsc::wait(ONLINE_TIMEOUT_US, || cpu.online.load(Ordering::Acquire)) {
            error!(
                "CPU {} (x2APIC ID {}) didn't come online in time, so hv starts no other",
                cpu.index, cpu.apic_id
            );
            return;
        }
    }
}

/// An AP's entry from the trampoline: it moves onto hv's page tables, whose root is `root`, sets
/// itself up, comes online, and parks. Until it moves, the startup page tables map only hv's image
/// and the direct map. A CPU that runs a root vCPU runs it instead of parking (`root::run`), and
/// the vCPU waits for the root to start it.
extern "C" fn ap_main(cpu: &'static PerCpu, root: u64) -> ! {
    paging::enter(root);
    // SAFETY: the bootstrap processor listed `cpu` for this AP, which starts only once, and hv's
    // page tables map its stacks for good.
    unsafe { percpu::install(cpu, stacks::ist(cpu.index)) };
    // SAFETY: the bootstrap processor built the IDT, and `install` loaded this CPU's TSS.
    unsafe { idt::load() };
    // An AP whose SMRR isn't the bootstrap processor's, or on which firmware left on a feature that
    // writes memory by itself, stays offline, and hv refuses to start (`locks::check_cpus`).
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
        #[cfg(feature = "test-child")]
        if !backend::svm_root() {
            child_smoke::kick(cpu);
        }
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
