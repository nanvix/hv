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
//! seconds. With `l1-only`, L1 checks its text alone; without it, a CPU that lacks SVM or nested
//! paging fails the run. QEMU then exits with 33 if nothing read wrong and no exception or other L2
//! exit came, else with 35. With `inject`, CPUs 1 and 2 make one of each, between lines that say so.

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
use core::mem;
use core::panic::PanicInfo;
use core::sync::atomic::AtomicBool;
use core::sync::atomic::Ordering::Relaxed;

use crate::check::View;
use crate::l2::Message;
use crate::stats::STATS;

/// The most CPUs that the probe runs on: QEMU's others stay parked.
pub const MAX_CPUS: usize = 16;
/// Each CPU's stack.
pub const STACK_SIZE: usize = 64 * 1024;

/// Whether the CPUs run no L2, as `l1-only` asks.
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

/// RSP, which tells what runs this, by the stack that it runs on.
pub fn rsp() -> usize {
    let rsp: usize;
    // SAFETY: reading RSP has no effects.
    unsafe { asm!("mov {}, rsp", out(reg) rsp, options(nomem, nostack, preserves_flags)) };
    rsp
}

/// The index of the CPU that runs this, in L1 or in L2.
pub fn cpu() -> usize {
    svm::l2_cpu().unwrap_or_else(|| (rsp() - (&raw const STACKS) as usize) / STACK_SIZE)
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
        for step in check::INJECT.iter().filter(|_| inject) {
            step.store(check::DUE, Relaxed);
        }
        let l1_only = words.clone().any(|word| word == "l1-only");
        if !l1_only && !svm::available() {
            serial::last(format_args!("wrr: no SVM with nested paging for L2"), false);
        }
        L1_ONLY.store(l1_only, Relaxed);
        time::calibrate();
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
        say!(
            "wrr: start seconds={seconds} cpus={cpus} l2={} inject={inject}",
            !l1_only
        );
    } else {
        idt::load();
    }
    run(cpu)
}

/// Runs CPU `cpu`'s checks, and its L2's, until the run's time is up. Each round starts with the tick,
/// so that a CPU that faults every time ends too, and with `inject` before it, whose last line comes
/// first.
extern "C" fn run(cpu: usize) -> ! {
    let mut ready = false;
    loop {
        check::inject(View::L1, cpu);
        stats::tick(cpu);
        if !L1_ONLY.load(Relaxed) {
            if !mem::replace(&mut ready, true) {
                svm::ready(cpu, l2::main);
            }
            while exit(cpu, svm::enter(cpu)) {}
            check::npt(cpu);
        }
        check::l1_text(View::L1, cpu);
    }
}

/// Handles CPU `cpu`'s L2 exit, given its code, information words, RIP and RAX, and says whether L2
/// goes on at once. At a VMMCALL, L1 does what L2 asks for, fetches the instruction again as hv's
/// exits make it, and resumes L2 past it, but at once if that's a flush, which L2 reads after. Any
/// other exit is reported, and L2 starts again.
fn exit(cpu: usize, exit: [u64; 5]) -> bool {
    let [code, .., rip, rax] = exit;
    assert!(code != svm::EXIT_INVALID, "VMRUN refused CPU {cpu}'s VMCB");
    if code != svm::EXIT_VMMCALL {
        idt::l2_exit(cpu, exit);
        svm::ready(cpu, l2::main);
        return false;
    }
    // SAFETY: RAX is null or a message of L2's, which L2 leaves alone until L1 resumes it.
    let message = unsafe { (rax as *const Message).as_ref() };
    match message {
        Some(&Message::Line(args)) => serial::line(args),
        Some(&Message::Last(args, clean)) => serial::last(args, clean),
        Some(Message::Flush) | None => {}
    }
    let flush = matches!(message, Some(Message::Flush));
    if !flush {
        check::fetch(cpu, rip);
    }
    svm::resume_at(cpu, rip + 3, flush);
    STATS[cpu].exits.fetch_add(1, Relaxed);
    flush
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
    let (cpu, l2) = (cpu(), svm::l2_cpu().is_some());
    serial::release(cpu);
    serial::last(format_args!("wrr: panic cpu={cpu} l2={l2}: {info}"), false)
}
