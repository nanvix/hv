// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A reproducer without hv for #2590 (docs/testing.md, "Wrong reads under nested WHPX"): a small
//! L1 that QEMU boots with `-kernel`, and that reads memory whose contents it knows, over and over,
//! on every vCPU, under the same stack as hv's scenarios. Each word that reads otherwise is
//! reported on COM1 with its address, the bytes as read and as expected, and re-reads that tell a
//! transient wrong read from a write.
//!
//! The BSP calibrates the TSC, copies L1's text aside, and starts the APs, and fails the run if
//! fewer CPUs start than the command line's `cpus=<n>`. Every CPU then compares the text with its
//! copy until the run's time is up (`seconds=<n>`), while the BSP prints a heartbeat every 10
//! seconds. QEMU then exits with 33 if nothing read wrong and no exception came, else with 35.
//! With `inject`, CPU 1 makes one of each, between lines that say so.

#![no_std]
#![no_main]

mod boot;
mod check;
mod idt;
mod serial;
mod stats;
mod time;

use core::arch::asm;
use core::panic::PanicInfo;
use core::sync::atomic::Ordering::Relaxed;

/// The most CPUs that the probe runs on: QEMU's others stay parked.
pub const MAX_CPUS: usize = 16;
/// Each CPU's stack.
pub const STACK_SIZE: usize = 64 * 1024;

#[repr(C, align(4096))]
struct Stacks([[u8; STACK_SIZE]; MAX_CPUS]);

static mut STACKS: Stacks = Stacks([[0; STACK_SIZE]; MAX_CPUS]);

/// Prints a line on COM1, whole, whichever CPUs print at once.
macro_rules! say {
    ($($arg:tt)*) => {
        $crate::serial::line(format_args!($($arg)*))
    };
}
pub(crate) use say;

/// The index of the CPU that runs this, by the stack it runs on.
pub fn cpu() -> usize {
    let rsp: usize;
    // SAFETY: reading RSP has no effects.
    unsafe { asm!("mov {}, rsp", out(reg) rsp, options(nomem, nostack, preserves_flags)) };
    (rsp - (&raw const STACKS) as usize) / STACK_SIZE
}

/// Where CPU `cpu` enters Rust, on its own stack: the BSP's is 0.
extern "C" fn cpu_main(cpu: usize) -> ! {
    if cpu == 0 {
        // First, so that an exception in the rest of the boot is reported, and fails the run.
        idt::init();
        let words = boot::cmdline().split_ascii_whitespace();
        let value = |key: &str| -> Option<u64> {
            words
                .clone()
                .find_map(|word| word.strip_prefix(key)?.parse().ok())
        };
        let (seconds, expected) = (value("seconds=").unwrap_or(60), value("cpus="));
        let inject = words.clone().any(|word| word == "inject");
        if inject {
            check::INJECT.store(check::DUE, Relaxed);
        }
        time::calibrate();
        check::init();
        let cpus = boot::start_aps(expected.map_or(MAX_CPUS, |expected| expected as usize));
        // Before the run's clock starts, which the APs' loops already read.
        if let Some(expected) = expected.filter(|&expected| expected > cpus as u64) {
            serial::last(
                format_args!("wrr: only {cpus} of {expected} CPUs started"),
                false,
            );
        }
        stats::start(seconds, cpus);
        say!("wrr: start seconds={seconds} cpus={cpus} inject={inject}");
    } else {
        idt::load();
    }
    run(cpu)
}

/// Runs CPU `cpu`'s checks until the run's time is up. Each round starts with the tick, so that a CPU
/// whose checks fault every time ends too, and with `inject` before it, whose last line comes first.
extern "C" fn run(cpu: usize) -> ! {
    loop {
        check::inject(cpu);
        stats::tick(cpu);
        check::l1_text(cpu);
    }
}

/// Starts CPU `cpu`'s checks again on a fresh stack, as after an exception.
pub fn restart(cpu: usize) -> ! {
    let top = (&raw const STACKS) as usize + (cpu + 1) * STACK_SIZE;
    // SAFETY: nothing on the CPU's stack is used again: `run` starts from scratch, and never
    // returns to the CALL, which leaves RSP as the ABI has it at a function's entry.
    unsafe {
        asm!("mov rsp, {}", "call {}", in(reg) top, sym run, in("rdi") cpu, options(noreturn))
    }
}

#[panic_handler]
fn panic(info: &PanicInfo) -> ! {
    let cpu = cpu();
    serial::release(cpu);
    serial::last(format_args!("wrr: panic cpu={cpu}: {info}"), false)
}
