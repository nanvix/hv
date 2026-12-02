// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Port I/O. The root owns the devices and reaches their ports directly, except COM1, hv's
//! console: under hv, its reads return 0xFF and its writes are dropped (docs/PLAN.md section 4.7).

use crate::cmdline::Env;
use crate::harness::Harness;
use crate::x86;

const COM1: u16 = 0x3f8;
const COM2: u16 = 0x2f8;
/// A 16550's eight registers, and its scratch register among them.
const REGISTERS: u16 = 8;
const SCRATCH: u16 = 7;

pub fn run(h: &mut Harness) {
    h.check("COM2's scratch register keeps a value", keeps(COM2));
    match h.env() {
        Env::Native => h.check("COM1's scratch register keeps a value", keeps(COM1)),
        Env::Hv => {
            // SAFETY: under hv, COM1's ports reach no device.
            let all = (0..REGISTERS).all(|port| unsafe { x86::inb(COM1 + port) } == 0xff);
            h.check("COM1's ports read 0xFF", all);
            // Whether a write reaches the UART shows only in hv's log, which this can't read.
            h.check("COM1's scratch register doesn't keep a value", !keeps(COM1));
        }
    }
}

/// Whether the 16550 at `base` reads back what its scratch register was given.
fn keeps(base: u16) -> bool {
    // SAFETY: the scratch register only holds a byte for software, and gets its value back.
    unsafe {
        let value = x86::inb(base + SCRATCH);
        x86::outb(base + SCRATCH, !value);
        let kept = x86::inb(base + SCRATCH) == !value;
        x86::outb(base + SCRATCH, value);
        kept
    }
}
