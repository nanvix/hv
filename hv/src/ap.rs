// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Starting the APs (docs/architecture/boot.md). The bootstrap processor starts each listed AP in
//! turn with INIT, a start-up IPI, and another one (SDM Vol. 3A §11.4.4.1), through the trampoline,
//! and waits for it to come online. Every AP, SMT siblings included, sets itself up with machine
//! checks enabled, since the trampoline takes CR4 over from the bootstrap processor: a broadcast
//! machine check that finds CR4.MCE clear on any thread shuts the machine down. Then it parks.
//!
//! An AP claims its start once it has left the trampoline, and the bootstrap processor gives up on
//! an AP that doesn't claim it in time, with the same atomic exchange. So exactly one of them
//! wins: either the AP runs, or it gets INIT, which stops it before the next AP reuses the
//! trampoline. An AP enters VMX root operation before it comes online.

use core::sync::atomic::{AtomicU32, Ordering};

use hv_intrinsics::cpu;
use hv_smp::x2apic::Icr;

use crate::percpu::{self, MAX_CPUS, PerCpu, Role};
#[cfg(feature = "test-shootdown")]
use crate::shootdown_smoke;
use crate::trampoline::Trampoline;
#[cfg(feature = "test-vmx")]
use crate::vmx_smoke;
use crate::{apic, idt, mitigation, paging, root, tsc, vmx};

/// The delays after INIT and after each start-up IPI (SDM Vol. 3A §11.4.4.1), and how long an AP
/// gets to claim its start and then to come online, in microseconds.
const INIT_DELAY_US: u64 = 10_000;
const STARTUP_DELAY_US: u64 = 200;
const TIMEOUT_US: u64 = 1_000_000;

const STACK_SIZE: usize = 32 << 10;

#[repr(C, align(4096))]
struct Stack([u8; STACK_SIZE]);

/// The APs' stacks: CPU *i*'s is entry *i* - 1.
static mut STACKS: [Stack; MAX_CPUS - 1] = [const { Stack([0; STACK_SIZE]) }; MAX_CPUS - 1];

/// The index of the AP that is starting, until it claims its start or the bootstrap processor
/// gives up on it.
static STARTING: AtomicU32 = AtomicU32::new(NONE);
const NONE: u32 = u32::MAX;

/// Starts the listed APs through `trampoline`, one at a time. Each one that comes online sets its
/// `online` flag.
///
/// # Safety
///
/// The bootstrap processor calls this once, after it listed the CPUs and set itself up, and the
/// startup page tables that the trampoline gives the APs stay in place, mapping what they map
/// now, until every AP has moved onto hv's page tables or got INIT.
pub unsafe fn start(trampoline: &Trampoline) {
    let stacks = &raw mut STACKS;
    for cpu in percpu::cpus().iter().skip(1) {
        // SAFETY: only the address is taken.
        let stack = unsafe { &raw mut (*stacks)[cpu.index as usize - 1] };
        // SAFETY: the previous AP left the trampoline or got INIT, so none runs it, and this AP's
        // stack is its own.
        unsafe { trampoline.prepare(ap_main, cpu, stack as u64 + STACK_SIZE as u64) };
        STARTING.store(cpu.index, Ordering::Relaxed);
        apic::send(Icr::init(cpu.apic_id));
        tsc::delay(INIT_DELAY_US);
        for _ in 0..2 {
            apic::send(Icr::startup(cpu.apic_id, trampoline.vector()));
            tsc::delay(STARTUP_DELAY_US);
        }
        let claimed = || STARTING.load(Ordering::Acquire) != cpu.index;
        if !tsc::wait(TIMEOUT_US, claimed) && settle(cpu.index) {
            apic::send(Icr::init(cpu.apic_id));
            tsc::delay(INIT_DELAY_US);
        } else {
            tsc::wait(TIMEOUT_US, || cpu.online.load(Ordering::Acquire));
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
    // SAFETY: the bootstrap processor listed `cpu` for this AP, which starts only once.
    unsafe { percpu::install(cpu) };
    // SAFETY: the bootstrap processor built the IDT, and `install` loaded this CPU's TSS.
    unsafe { idt::load() };
    // The bootstrap processor checked that the processor has an x2APIC.
    if apic::enable() {
        // SAFETY: this is the CPU's own data, it isn't online yet, it has moved onto hv's page
        // tables, which it keeps, and the bootstrap processor recorded where hv's image is before
        // it started the APs.
        unsafe { vmx::start(cpu) };
        #[cfg(feature = "test-vmx")]
        // SAFETY: this is the CPU's own data, and it isn't online yet.
        unsafe {
            vmx_smoke::run(cpu)
        };
        mitigation::enumerate(cpu);
        cpu.online.store(true, Ordering::Release);
        #[cfg(feature = "test-shootdown")]
        shootdown_smoke::ap(cpu);
        if cpu.role == Role::Root {
            root::run(cpu, None);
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
