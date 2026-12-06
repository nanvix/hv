// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The flat test payload that the `child-restart` scenario runs in a child partition (docs/PLAN.md
//! section 9.4, `child-tests`): it greets, then resets its machine, as Linux's `reboot=pci` does,
//! through the reset control register at port 0xCF9: 02h selects a hard reset, and 06h adds
//! RST_CPU, which resets. hv-testvmm then exits with status 3, which hvctl's service restarts the
//! partition on, where its manifest asks (docs/hvctl.md, "Restarts").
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
/// The reset control register.
const RESET: u16 = 0xcf9;
/// SYS_RST, which selects a hard reset, and RST_CPU, which resets.
const SYS_RST: u8 = 1 << 1;
const RST_CPU: u8 = 1 << 2;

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
    let _ = writeln!(Console, "reset-payload: resetting");
    out(RESET, SYS_RST);
    out(RESET, SYS_RST | RST_CPU);
    // hv-testvmm doesn't run the VP again.
    loop {
        core::hint::spin_loop();
    }
}

#[panic_handler]
fn panic(info: &PanicInfo) -> ! {
    let _ = writeln!(Console, "reset-payload: {info}");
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
