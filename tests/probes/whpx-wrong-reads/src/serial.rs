// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! COM1, which QEMU's `-serial` captures, a whole line at a time whichever CPUs print, and QEMU's
//! `isa-debug-exit` device.

use core::arch::asm;
use core::fmt::{self, Write};
use core::hint::spin_loop;
use core::sync::atomic::AtomicUsize;
use core::sync::atomic::Ordering::{Acquire, Relaxed, Release};

use crate::l2::{self, Message};
use crate::{svm, time};

const COM1: u16 = 0x3f8;
const LINE_STATUS: u16 = COM1 + 5;
const TRANSMIT_EMPTY: u8 = 1 << 5;
/// The `isa-debug-exit` port (`-device isa-debug-exit,iobase=0xf4,iosize=0x04`): QEMU exits with
/// `(value << 1) | 1`.
const DEBUG_EXIT: u16 = 0xf4;

/// The CPU that prints a line, plus one, or 0, or LAST once the run's last line has COM1.
static HOLDER: AtomicUsize = AtomicUsize::new(0);
const LAST: usize = usize::MAX;

struct Com1;

impl Write for Com1 {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        for byte in text.bytes() {
            while inb(LINE_STATUS) & TRANSMIT_EMPTY == 0 {
                spin_loop();
            }
            outb(COM1, byte);
        }
        Ok(())
    }
}

/// Waits for COM1, and takes it for this CPU.
fn take() {
    let me = crate::cpu() + 1;
    while HOLDER.compare_exchange(0, me, Acquire, Relaxed).is_err() {
        spin_loop();
    }
}

/// Prints `args` and a newline, as one line. L2 has L1 print them, as its own port accesses exit to
/// L1, which could then wait for good for the lock that L2 holds.
pub fn line(args: fmt::Arguments) {
    if svm::l2_cpu().is_some() {
        return l2::vmmcall(&Message::Line(args));
    }
    take();
    let _ = Com1.write_fmt(args);
    let _ = Com1.write_str("\n");
    free(crate::cpu());
}

/// Prints `args` as the run's last line, and ends the run as `exit` does. It waits a second at most
/// for a line under way, as the CPU that prints it may be stuck, and then keeps COM1, so no other
/// CPU's line can start after it and be cut short when QEMU exits.
pub fn last(args: fmt::Arguments, clean: bool) -> ! {
    while svm::l2_cpu().is_some() {
        l2::vmmcall(&Message::Last(args, clean));
    }
    let end = time::rdtsc() + time::ms(1000);
    while HOLDER.compare_exchange(0, LAST, Acquire, Relaxed).is_err() && time::rdtsc() < end {
        spin_loop();
    }
    HOLDER.store(LAST, Relaxed);
    let _ = Com1.write_fmt(args);
    let _ = Com1.write_str("\n");
    exit(clean)
}

/// Frees COM1 if CPU `cpu` held it, as when an exception or a panic cut its line short, and says
/// whether it did.
pub fn free(cpu: usize) -> bool {
    HOLDER
        .compare_exchange(cpu + 1, 0, Release, Relaxed)
        .is_ok()
}

/// Frees COM1 if CPU `cpu` held it, and ends the line that it cut short.
pub fn release(cpu: usize) {
    if free(cpu) {
        line(format_args!(""));
    }
}

/// Ends the run: QEMU exits with 33 if `clean`, else with 35.
pub fn exit(clean: bool) -> ! {
    outb(DEBUG_EXIT, if clean { 0x10 } else { 0x11 });
    loop {
        // SAFETY: HLT only waits for an interrupt, which QEMU's exit forestalls.
        unsafe { asm!("cli", "hlt", options(nomem, nostack)) };
    }
}

pub fn outb(port: u16, value: u8) {
    // SAFETY: the probe owns the ports it writes: COM1, the PIT, and isa-debug-exit.
    unsafe { asm!("out dx, al", in("dx") port, in("al") value, options(nomem, nostack)) };
}

pub fn inb(port: u16) -> u8 {
    let value: u8;
    // SAFETY: reading COM1's line status or port 61h has no side effects.
    unsafe { asm!("in al, dx", out("al") value, in("dx") port, options(nomem, nostack)) };
    value
}
