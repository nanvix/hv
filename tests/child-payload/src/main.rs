// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The flat test payload that the `child-payload` scenario runs in a child partition, through
//! `hvctl` and `hv-testvmm` (docs/PLAN.md section 8.2): it greets, ticks for a few seconds, so
//! that the scenario can pause and stop it, and exits with status 0.
//!
//! hv-testvmm starts it at its first byte, at 1 MiB, in 64-bit mode with interrupts off and the
//! stack at the top of memory. It prints the bytes that it writes to port 0xE9, and stops it when
//! it writes its exit status to port 0xF4.

#![no_std]
#![no_main]

use core::arch::{asm, global_asm};
use core::fmt::{self, Write};
use core::panic::PanicInfo;

/// hv-testvmm's console port.
const CONSOLE: u16 = 0xe9;
/// hv-testvmm's exit port.
const EXIT: u16 = 0xf4;
/// How many times the payload ticks before it exits.
const TICKS: u32 = 10;
/// The TSC cycles between ticks: about half a second at today's TSC rates.
const TICK_CYCLES: u64 = 1 << 30;

// The entry, at the image's first byte (child-payload.ld).
global_asm!(
    ".section .text.entry, \"ax\"",
    ".global _start",
    "_start:",
    "call {main}",
    "ud2",
    main = sym main,
);

extern "C" fn main() -> ! {
    let mut console = Console;
    let _ = writeln!(console, "child-payload: hello from a child partition");
    for tick in 1..=TICKS {
        wait(TICK_CYCLES);
        let _ = writeln!(console, "child-payload: tick {tick} of {TICKS}");
    }
    let _ = writeln!(console, "child-payload: done");
    exit(0)
}

#[panic_handler]
fn panic(info: &PanicInfo) -> ! {
    let _ = writeln!(Console, "child-payload: {info}");
    exit(1)
}

/// hv-testvmm's console.
struct Console;

impl Write for Console {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        for byte in text.bytes() {
            out(CONSOLE, byte);
        }
        Ok(())
    }
}

/// Ends the run with `status`.
fn exit(status: u8) -> ! {
    out(EXIT, status);
    // hv-testvmm doesn't run the VP again.
    loop {
        core::hint::spin_loop();
    }
}

/// Spins for `cycles` TSC cycles.
fn wait(cycles: u64) {
    let start = tsc();
    while tsc().wrapping_sub(start) < cycles {
        core::hint::spin_loop();
    }
}

fn tsc() -> u64 {
    let (low, high): (u32, u32);
    // SAFETY: RDTSC only reads the time-stamp counter.
    unsafe {
        asm!("rdtsc", out("eax") low, out("edx") high, options(nomem, nostack, preserves_flags))
    };
    u64::from(high) << 32 | u64::from(low)
}

fn out(port: u16, value: u8) {
    // SAFETY: hv-testvmm handles the payload's port writes, which touch no memory.
    unsafe {
        asm!("out dx, al", in("dx") port, in("al") value, options(nomem, nostack, preserves_flags))
    };
}
