// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Port I/O. The root owns the devices and reaches their ports directly, except COM1, hv's
//! console: under hv, its reads return all ones and its writes are dropped (docs/PLAN.md section
//! 4.7). hv doesn't emulate string I/O, so INS and OUTS on COM1 raise #GP there (`root-vmx`).

use crate::catch::{self, GP};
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
    h.check(
        "INS and OUTS reach COM2's scratch register",
        strings_reach(COM2),
    );
    match h.env() {
        Env::Native => {
            h.check("COM1's scratch register keeps a value", keeps(COM1));
            h.check(
                "INS and OUTS reach COM1's scratch register",
                strings_reach(COM1),
            );
        }
        Env::Hv => {
            // SAFETY: under hv, COM1's ports reach no device.
            let all = (0..REGISTERS).all(|port| unsafe { x86::inb(COM1 + port) } == 0xff);
            h.check("COM1's ports read 0xFF", all);
            // SAFETY: as above.
            let wide = [0, 4].map(|port| unsafe { x86::inl(COM1 + port) }) == [u32::MAX; 2];
            h.check("COM1's ports read all ones as doublewords too", wide);
            // Whether a write reaches the UART shows only in hv's log, which this can't read.
            h.check("COM1's scratch register doesn't keep a value", !keeps(COM1));
            let ins = (0..REGISTERS).all(|port| {
                // SAFETY: as above.
                let read = unsafe { catch::insb(COM1 + port) };
                read.is_err_and(|exception| exception.vector == GP)
            });
            h.check("INS from each of COM1's ports raises #GP", ins);
            // SAFETY: as above, and the scratch register would only hold the byte if it got there.
            let outs = unsafe { catch::outsb(COM1 + SCRATCH, 0) };
            h.check_raises("OUTS to COM1's scratch register raises #GP", outs, GP);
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

/// Whether INSB reads back what OUTSB wrote to the scratch register of the 16550 at `base`.
fn strings_reach(base: u16) -> bool {
    // SAFETY: the scratch register only holds a byte for software, and gets its value back.
    unsafe {
        let value = x86::inb(base + SCRATCH);
        let wrote = catch::outsb(base + SCRATCH, !value);
        let read = catch::insb(base + SCRATCH);
        x86::outb(base + SCRATCH, value);
        wrote.is_ok() && read.is_ok_and(|read| read == !value)
    }
}
