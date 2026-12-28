// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Stopping hv: after a fatal error, or once there's nothing left to run.
//!
//! A fatal error fails stop. hv's invariants may no longer hold, so no CPU may run a partition
//! again: the CPU that reports the error first kicks every other CPU that runs hv, and each of them
//! stops for good, from that NMI or before it would enter a partition again ([`park_if_stopping`]).
//! The report, the panic screen, and the reset then depend on no other CPU: the reporting CPU takes
//! no lock, and takes the log over from a record that a stopped CPU left unfinished.
//!
//! Under a hypervisor, hv runs in a test, so it ends the run through QEMU's isa-debug-exit device:
//! QEMU exits with `(code << 1) | 1`. On bare metal, a fatal error resets the platform, after the
//! panic screen has shown for BootInfo's `panic_seconds`. A triple fault isn't a way out: under
//! QEMU with WHPX, it hangs the VM instead of resetting it.

#[cfg(any(feature = "test-crash", feature = "test-hang"))]
use core::sync::atomic::AtomicBool;
use core::sync::atomic::{AtomicU32, Ordering};

use hv_abi::boot::LogLevel;
use hv_intrinsics::{cpu, port};
use hv_smp::x2apic::Icr;

use crate::log::{error, info};
use crate::percpu::{self, PerCpu};
use crate::{apic, log, tsc};

/// The first record of every fatal error's report, which the bare-metal ladder's runner looks for
/// to tell a stop from a hang (docs/architecture/crash-diagnostics.md). No other record starts so.
const FATAL: &str = "fatal error; hv stops";

const DEBUG_EXIT_PORT: u16 = 0xf4;
const DEBUG_EXIT_SUCCESS: u8 = 0x10;
const DEBUG_EXIT_FAILURE: u8 = 0x11;

/// The reset control register, and its system-reset and CPU-reset bits.
const RESET_CONTROL_PORT: u16 = 0xcf9;
const RESET_SYSTEM: u8 = 1 << 1;
const RESET_CPU: u8 = 1 << 2;

/// CPUID.01H:ECX\[31\]: a hypervisor is present.
const CPUID_HYPERVISOR: u32 = 1 << 31;

/// How long the reporting CPU waits for the others to stop, in microseconds, on bare metal: an NMI
/// takes microseconds to arrive, and a partition's NMI exit as long to reach a check.
const STOP_US: u64 = 100_000;
/// How many times longer it waits under a hypervisor, whose host may not run a vCPU meanwhile, as
/// the watchdog's limits are.
const NESTED_SCALE: u64 = 5;

/// The index plus 1 of the CPU that reports a fatal error, or 0 while none does. A CPU that a command
/// of the root's holds in its NMI handler reads it too (`smi`).
pub static STOPPING: AtomicU32 = AtomicU32::new(0);

/// Whether a fatal error resets the platform even in a test run, for the test-crash and test-hang
/// hooks.
#[cfg(any(feature = "test-crash", feature = "test-hang"))]
static RESET_IN_TESTS: AtomicBool = AtomicBool::new(false);

/// Makes a fatal error reset the platform even in a test run, instead of ending the run.
#[cfg(any(feature = "test-crash", feature = "test-hang"))]
pub fn reset_in_tests() {
    RESET_IN_TESTS.store(true, Ordering::Relaxed);
}

/// Stops hv after a fatal error, which `report` logs. The first CPU to call this reports: it kicks
/// every other CPU that runs hv, which then stops for good, takes the consoles over, so that the
/// report reaches the log ring and the persistent log region, logs [`FATAL`], whatever the log's
/// level, and then the report, logs whether the others stopped, and shows the panic screen. If
/// another fatal error arrives on the reporting CPU while it reports, as when reporting faults, hv
/// stops without reporting it, and a fatal error on another CPU meanwhile stops that CPU for good,
/// so that the report and its reset go on. The calling CPU's per-CPU data must be installed, as it
/// is once hv runs on its IDT.
pub fn fatal(report: impl FnOnce()) -> ! {
    let cpu = percpu::current();
    let me = cpu.index + 1;
    let mut screen = None;
    match STOPPING.compare_exchange(0, me, Ordering::Relaxed, Ordering::Relaxed) {
        Ok(_) => {
            let kicked = stop_others(cpu);
            log::take_over();
            log::write_unfiltered(LogLevel::ERROR, format_args!("{FATAL}"));
            report();
            if kicked {
                await_others(cpu);
                #[cfg(feature = "test-crash")]
                crate::hooks::check_stopped();
            }
            screen = log::panic_screen();
        }
        Err(reporter) if reporter != me => park(),
        Err(_) => {}
    }
    #[cfg(any(feature = "test-crash", feature = "test-hang"))]
    let end_run = !RESET_IN_TESTS.load(Ordering::Relaxed);
    #[cfg(not(any(feature = "test-crash", feature = "test-hang")))]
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

/// Stops this CPU for good if another CPU reports a fatal error: hv's invariants may no longer
/// hold, so no CPU may enter a partition again. hv's NMI handler calls this once it has consumed
/// the kick flag and done what an access of the root's to the SMI command port asks of it
/// (`smi::nmi`), so the reporting CPU's kick stops a CPU wherever it is in hv. A partition's run
/// loop must call it right before each VM entry, and give the NMI of each NMI exit to that handler
/// (`Backend::take_nmi`): a CPU that the kick finds in a partition then stops at its NMI exit, and
/// one that checked just before the report began takes the kick's NMI as soon as it enters. The
/// reporting CPU itself goes on.
pub fn park_if_stopping() {
    let reporter = STOPPING.load(Ordering::Relaxed);
    if reporter != 0 && reporter != percpu::current().index + 1 {
        park();
    }
}

/// Kicks every other CPU that runs hv, so that it stops for good ([`park_if_stopping`]). Returns
/// whether it could: a CPU that isn't online yet may not have its x2APIC on, and the others then
/// stop only before they enter a partition.
///
/// Unlike `smp::kick`, it sends the NMI even if the CPU's kick flag is set already: the CPU that
/// set it may have stopped before it sent its own NMI. An NMI more than the flag counts does no
/// harm here, since the CPU stops at the first NMI that it takes, before it would pass one on to
/// the root.
fn stop_others(me: &PerCpu) -> bool {
    if !me.online.load(Ordering::Acquire) {
        return false;
    }
    for cpu in others(me) {
        // The flag's release makes `STOPPING` visible to the handler's `smp::take_kick`, as a
        // kick's post is.
        cpu.kick.store(true, Ordering::Release);
        apic::send(Icr::nmi(cpu.apic_id));
    }
    true
}

/// Waits for the other CPUs that run hv to stop, for at most 100 ms (500 ms under a hypervisor),
/// and logs whether they did: a CPU that blocks NMIs, as one stuck in its NMI handler does, can't.
fn await_others(me: &PerCpu) {
    let scale = if cpu::cpuid(1, 0).ecx & CPUID_HYPERVISOR != 0 {
        NESTED_SCALE
    } else {
        1
    };
    let _ = tsc::wait(STOP_US * scale, || {
        others(me).all(|cpu| cpu.stopped.load(Ordering::Acquire))
    });
    let (mut count, mut stopped) = (0, 0);
    for cpu in others(me) {
        count += 1;
        if cpu.stopped.load(Ordering::Acquire) {
            stopped += 1;
        } else {
            error!("CPU {} didn't stop", cpu.index);
        }
    }
    if count == 0 {
        return;
    }
    if stopped == count {
        info!("the other CPUs stopped: {stopped} of {count}");
    } else {
        error!("the other CPUs stopped: {stopped} of {count}");
    }
}

/// The other CPUs that run hv.
pub fn others(me: &PerCpu) -> impl Iterator<Item = &'static PerCpu> {
    percpu::cpus()
        .iter()
        .filter(move |cpu| cpu.index != me.index && cpu.online.load(Ordering::Acquire))
}

/// Stops this CPU for good, once another CPU reports a fatal error: it says so to the reporting
/// CPU, which may take the log over from a record that it left unfinished, and halts in a loop,
/// with interrupts off, as hv always runs. An SMI that wakes the CPU resumes the loop, and an NMI
/// stops it again in the NMI handler, which never returns from it, so NMIs then stay blocked too.
fn park() -> ! {
    percpu::current().stopped.store(true, Ordering::Release);
    halt()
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
