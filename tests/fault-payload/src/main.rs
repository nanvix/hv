// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The flat test payload that the `child-triple-fault` scenario runs in a child partition
//! (docs/PLAN.md section 9.4, `child-tests`): it greets, then triple-faults on purpose. It loads an
//! empty IDT and raises #UD, which the processor can't deliver, nor the #GP and the #DF that
//! follow, so it shuts down: hv stops the VP, and hv-testvmm reports the triple fault.
//!
//! hv-testvmm runs it as it runs child-payload (tests/child-payload): from its first byte, at
//! 1 MiB, in 64-bit mode with interrupts off. It prints the bytes that it writes to port 0xE9, and
//! stops it when it writes its exit status to port 0xF4, which this payload does only if it panics.

#![no_std]
#![no_main]

use core::arch::{asm, global_asm};
use core::fmt::{self, Write};
use core::panic::PanicInfo;

/// hv-testvmm's console port.
const CONSOLE: u16 = 0xe9;
/// hv-testvmm's exit port.
const EXIT: u16 = 0xf4;

// The entry, at the image's first byte (child-payload.ld).
global_asm!(
    ".section .text.entry, \"ax\"",
    ".global _start",
    "_start:",
    "call {main}",
    "ud2",
    main = sym main,
);

/// The IDT register's value for LIDT, a 2-byte limit and then an 8-byte base: an IDT whose limit
/// takes in no gate, not even vector 0's.
static EMPTY_IDT: [u8; 10] = [0; 10];

extern "C" fn main() -> ! {
    let _ = writeln!(Console, "fault-payload: triple-faulting on purpose");
    // SAFETY: once the IDT is empty, the processor can deliver no exception: UD2's #UD becomes a
    // #GP, the #GP a #DF, and the #DF a shutdown, which ends the payload on purpose. LIDT only reads
    // EMPTY_IDT.
    unsafe {
        asm!(
            "lidt [{idtr}]",
            "ud2",
            idtr = in(reg) EMPTY_IDT.as_ptr(),
            options(nostack, noreturn),
        )
    }
}

#[panic_handler]
fn panic(info: &PanicInfo) -> ! {
    let _ = writeln!(Console, "fault-payload: {info}");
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

fn out(port: u16, value: u8) {
    // SAFETY: hv-testvmm handles the payload's port writes, which touch no memory.
    unsafe {
        asm!("out dx, al", in("dx") port, in("al") value, options(nomem, nostack, preserves_flags))
    };
}
