// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Stopping hv: after a fatal error, or once there's nothing left to run.
//!
//! Under a hypervisor, hv runs in a test, so it ends the run through QEMU's isa-debug-exit device:
//! QEMU exits with `(code << 1) | 1`. On bare metal, a fatal error resets the platform, after the
//! panic screen has shown for BootInfo's `panic_seconds`. A triple fault isn't a way out: under
//! QEMU with WHPX, it hangs the VM instead of resetting it.

#[cfg(feature = "test-crash")]
use core::sync::atomic::AtomicBool;
use core::sync::atomic::{AtomicU32, Ordering};

use hv_intrinsics::{cpu, port};

use crate::{log, percpu, tsc};

const DEBUG_EXIT_PORT: u16 = 0xf4;
const DEBUG_EXIT_SUCCESS: u8 = 0x10;
const DEBUG_EXIT_FAILURE: u8 = 0x11;

/// The reset control register, and its system-reset and CPU-reset bits.
const RESET_CONTROL_PORT: u16 = 0xcf9;
const RESET_SYSTEM: u8 = 1 << 1;
const RESET_CPU: u8 = 1 << 2;

/// CPUID.01H:ECX\[31\]: a hypervisor is present.
const CPUID_HYPERVISOR: u32 = 1 << 31;

/// The index plus 1 of the CPU that reports a fatal error, or 0 while none does.
static STOPPING: AtomicU32 = AtomicU32::new(0);

/// Whether a fatal error resets the platform even in a test run, for the test-crash hook.
#[cfg(feature = "test-crash")]
static RESET_IN_TESTS: AtomicBool = AtomicBool::new(false);

/// Makes a fatal error reset the platform even in a test run, instead of ending the run.
#[cfg(feature = "test-crash")]
pub fn reset_in_tests() {
    RESET_IN_TESTS.store(true, Ordering::Relaxed);
}

/// Stops hv after a fatal error, which `report` logs. The reporting CPU takes the consoles over, so
/// that the report reaches the log ring, the GOP console, and the persistent log region, and then
/// shows the panic screen. The first CPU to call this reports: if another fatal error arrives on
/// that CPU while it reports, as when reporting faults, hv stops without reporting it, and a fatal
/// error on another CPU meanwhile only halts that CPU, so that the report and its reset go on. The
/// calling CPU's per-CPU data must be installed, as it is once hv runs on its IDT.
pub fn fatal(report: impl FnOnce()) -> ! {
    let me = percpu::current().index + 1;
    let mut screen = None;
    match STOPPING.compare_exchange(0, me, Ordering::Relaxed, Ordering::Relaxed) {
        Ok(_) => {
            log::take_over();
            report();
            screen = log::panic_screen();
        }
        Err(reporter) if reporter != me => halt(),
        Err(_) => {}
    }
    #[cfg(feature = "test-crash")]
    let end_run = !RESET_IN_TESTS.load(Ordering::Relaxed);
    #[cfg(not(feature = "test-crash"))]
    let end_run = true;
    if end_run {
        debug_exit(DEBUG_EXIT_FAILURE);
    }
    if let Some(seconds) = screen {
        tsc::delay_seconds(u64::from(seconds));
    }
    // SAFETY: setting the reset bits resets the platform, which ends hv on purpose.
    unsafe {
        port::write_u8(RESET_CONTROL_PORT, RESET_SYSTEM);
        port::write_u8(RESET_CONTROL_PORT, RESET_SYSTEM | RESET_CPU);
    }
    halt()
}

/// Stops hv once it has nothing left to run.
pub fn done() -> ! {
    debug_exit(DEBUG_EXIT_SUCCESS);
    halt()
}

/// Whether hv is stopping after a fatal error, whose report has started.
pub fn stopping() -> bool {
    STOPPING.load(Ordering::Relaxed) != 0
}

/// Ends a test run with `code`, if hv runs under a hypervisor.
fn debug_exit(code: u8) {
    if cpu::cpuid(1, 0).ecx & CPUID_HYPERVISOR != 0 {
        // SAFETY: under QEMU, the port ends the run; elsewhere, nothing decodes it.
        unsafe { port::write_u8(DEBUG_EXIT_PORT, code) };
    }
}

fn halt() -> ! {
    loop {
        cpu::halt();
    }
}
