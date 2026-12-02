// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! COM1 output, which QEMU's `-serial` option captures, and QEMU's `isa-debug-exit` device.

use core::arch::asm;
use core::fmt;

const COM1: u16 = 0x3f8;
const LINE_STATUS: u16 = COM1 + 5;
const TRANSMIT_EMPTY: u8 = 1 << 5;
/// The `isa-debug-exit` port (`-device isa-debug-exit,iobase=0xf4,iosize=0x04`).
const DEBUG_EXIT: u16 = 0xf4;

/// The first serial port, as firmware or QEMU's reset state leaves it.
pub struct Com1;

impl fmt::Write for Com1 {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        for byte in text.bytes() {
            while inb(LINE_STATUS) & TRANSMIT_EMPTY == 0 {}
            outb(COM1, byte);
        }
        Ok(())
    }
}

/// Exits QEMU with status 33 if `passed`, else 35: QEMU exits with `(value << 1) | 1`.
pub fn exit_qemu(passed: bool) -> ! {
    outb(DEBUG_EXIT, if passed { 0x10 } else { 0x11 });
    loop {
        // SAFETY: `hlt` only pauses the CPU until the next interrupt; it touches no memory.
        unsafe { asm!("hlt", options(nomem, nostack)) };
    }
}

fn outb(port: u16, value: u8) {
    // SAFETY: the probe owns COM1 and the debug-exit port; writing them has no memory effects.
    unsafe { asm!("out dx, al", in("dx") port, in("al") value, options(nomem, nostack)) };
}

fn inb(port: u16) -> u8 {
    let value: u8;
    // SAFETY: reading COM1's line status register has no side effects.
    unsafe { asm!("in al, dx", out("al") value, in("dx") port, options(nomem, nostack)) };
    value
}
