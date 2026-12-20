// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A reproducer without hv for #2590 (docs/testing.md, "Wrong reads under nested WHPX"): a small
//! L1 that QEMU boots with `-kernel`, and that reads memory whose contents it knows, over and over,
//! on every vCPU, under the same stack as hv's scenarios. Each word that reads otherwise is
//! reported on COM1 with its address, the bytes as read and as expected, and re-reads that tell a
//! transient wrong read from a write.
//!
//! The BSP calibrates the TSC, copies L1's text aside, builds the NPT and fills the data pages, and
//! starts the APs, and fails the run if fewer CPUs start than the command line's `cpus=<n>`. Every
//! CPU then runs an L2 of its own under SVM with nested paging, which checks the text and the data
//! pages through the nested translation, and exits to L1 after each round. L1 then checks the text
//! itself, reads a slice of the data pages through its walk of the NPT, and fetches the bytes at
//! L2's RIP, until the run's time is up (`seconds=<n>`), while the BSP prints a heartbeat every 10
//! seconds. With `l1-only`, or without SVM and nested paging, L1 checks its text alone. QEMU then
//! exits with 33 if nothing read wrong and no exception or other L2 exit came, else with 35.

#![no_std]
#![no_main]

mod boot;
mod check;
mod idt;
mod l2;
mod serial;
mod stats;
mod svm;
mod time;

use core::arch::asm;
use core::panic::PanicInfo;
use core::sync::atomic::AtomicBool;
use core::sync::atomic::Ordering::Relaxed;

use crate::check::View;
use crate::stats::STATS;

/// The most CPUs that the probe runs on: QEMU's others stay parked.
pub const MAX_CPUS: usize = 16;
/// Each CPU's stack.
pub const STACK_SIZE: usize = 64 * 1024;

/// Whether the CPUs run no L2.
static L1_ONLY: AtomicBool = AtomicBool::new(false);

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
        let inject = words.clone().any(|word| word == "inject");
        check::INJECT
            .iter()
            .for_each(|flag| flag.store(inject, Relaxed));
        let l1_only = words.clone().any(|word| word == "l1-only") || !svm::available();
        L1_ONLY.store(l1_only, Relaxed);
        time::calibrate();
        idt::init();
        check::init();
        if !l1_only {
            svm::init();
        }
        let cpus = boot::start_aps(expected.map_or(MAX_CPUS, |expected| expected as usize));
        // Before the run's clock starts, which the APs' loops already read.
        if let Some(expected) = expected.filter(|&expected| expected > cpus as u64) {
            serial::last(
                format_args!("wrr: only {cpus} of {expected} CPUs started"),
                false,
            );
        }
        stats::start(seconds, cpus);
        say!("wrr: start seconds={seconds} cpus={cpus} l2={}", !l1_only);
    } else {
        idt::load();
    }
    run(cpu)
}

/// Runs CPU `cpu`'s checks, and its L2's, until the run's time is up.
extern "C" fn run(cpu: usize) -> ! {
    let l2 = !L1_ONLY.load(Relaxed);
    if l2 {
        svm::ready(cpu, l2::main);
    }
    loop {
        if l2 {
            exit(cpu, svm::enter(cpu));
            check::npt(cpu);
        }
        check::text(View::L1, cpu);
        check::inject(View::L1, cpu);
        stats::tick(cpu);
    }
}

/// Handles CPU `cpu`'s L2 exit, given its code, information words and RIP. At a VMMCALL, L1 reports
/// what L2 handed over, fetches the instruction again as hv's exits make it, and resumes L2 past it.
/// Any other exit is reported, and L2 starts again.
fn exit(cpu: usize, exit: [u64; 4]) {
    let [code, .., rip] = exit;
    assert!(code != svm::EXIT_INVALID, "VMRUN refused CPU {cpu}'s VMCB");
    if code != svm::EXIT_VMMCALL {
        idt::l2_exit(cpu, exit);
        svm::ready(cpu, l2::main);
        return;
    }
    if let Some(mismatch) = l2::take(cpu) {
        say!("wrr: mismatch {mismatch}");
    }
    check::fetch(cpu, rip);
    svm::resume_at(cpu, rip + 3);
    STATS[cpu].exits.fetch_add(1, Relaxed);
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
