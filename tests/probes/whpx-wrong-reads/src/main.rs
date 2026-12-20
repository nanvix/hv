// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A reproducer without hv for #2590 (docs/testing.md, "Wrong reads under nested WHPX"): a small
//! L1 that QEMU boots with `-kernel`, and that will read memory whose contents it knows, over and
//! over, on every vCPU, under the same stack as hv's scenarios.
//!
//! The BSP calibrates the TSC and starts the APs, and fails the run if fewer CPUs start than the
//! command line's `cpus=<n>`. Every CPU then runs its loop until the run's time is up
//! (`seconds=<n>`), while the BSP prints a heartbeat every 10 seconds with each CPU's passes. QEMU
//! then exits with 33.

#![no_std]
#![no_main]

mod boot;
mod serial;
mod stats;
mod time;

use core::arch::asm;
use core::panic::PanicInfo;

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
        let words = boot::cmdline().split_ascii_whitespace();
        let value = |key: &str| -> Option<u64> {
            words
                .clone()
                .find_map(|word| word.strip_prefix(key)?.parse().ok())
        };
        let (seconds, expected) = (value("seconds=").unwrap_or(60), value("cpus="));
        time::calibrate();
        let cpus = boot::start_aps(expected.map_or(MAX_CPUS, |expected| expected as usize));
        stats::start(seconds, cpus);
        say!("wrr: start seconds={seconds} cpus={cpus}");
        if let Some(expected) = expected.filter(|&expected| expected > cpus as u64) {
            say!("wrr: only {cpus} of {expected} CPUs started");
            serial::exit(false);
        }
    }
    run(cpu)
}

/// Runs CPU `cpu`'s loop until the run's time is up.
fn run(cpu: usize) -> ! {
    loop {
        stats::pass(cpu);
        stats::tick(cpu);
    }
}

#[panic_handler]
fn panic(info: &PanicInfo) -> ! {
    let cpu = cpu();
    serial::release(cpu);
    say!("wrr: panic cpu={cpu}: {info}");
    serial::exit(false)
}
