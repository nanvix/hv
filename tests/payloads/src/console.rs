// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The console: a 16550 UART. Under hv, COM1 is hv's, and the root's console is on COM2
//! (docs/PLAN.md section 4.7), so the payload prints there unless its command line says otherwise.

use core::fmt::{self, Write};
use core::hint;
use core::sync::atomic::{AtomicBool, AtomicU16, Ordering};

use crate::x86;

/// The I/O ports of COM1 to COM4, which Linux names ttyS0 to ttyS3.
pub const PORTS: [u16; 4] = [0x3f8, 0x2f8, 0x3e8, 0x2e8];
/// COM2.
pub const DEFAULT: u16 = PORTS[1];

const DATA: u16 = 0;
const INTERRUPT_ENABLE: u16 = 1;
const FIFO_CONTROL: u16 = 2;
const LINE_CONTROL: u16 = 3;
const MODEM_CONTROL: u16 = 4;
const LINE_STATUS: u16 = 5;
const TRANSMIT_EMPTY: u8 = 1 << 5;

static BASE: AtomicU16 = AtomicU16::new(DEFAULT);
/// Keeps the CPUs' lines whole. A CPU that waits for it too long prints anyway, so that a CPU that
/// stops while it prints can't silence the others.
static LOCK: AtomicBool = AtomicBool::new(false);
const LOCK_SPINS: u32 = 10_000_000;

/// Makes the UART at `base` the console, programmed for 115200 baud, 8N1, and no interrupts.
pub fn init(base: u16) {
    BASE.store(base, Ordering::Relaxed);
    // SAFETY: the UART's registers have no memory effects.
    unsafe {
        x86::outb(base + INTERRUPT_ENABLE, 0);
        x86::outb(base + LINE_CONTROL, 0x80); // divisor latch access
        x86::outb(base + DATA, 1); // divisor 1: 115200 baud
        x86::outb(base + INTERRUPT_ENABLE, 0);
        x86::outb(base + LINE_CONTROL, 0x03); // 8N1
        x86::outb(base + FIFO_CONTROL, 0x07); // enable and clear the FIFOs
        x86::outb(base + MODEM_CONTROL, 0x03); // DTR and RTS
    }
}

/// Prints `args` on the console.
pub fn print(args: fmt::Arguments) {
    let locked = (0..LOCK_SPINS).any(|_| {
        let free = LOCK.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed);
        hint::spin_loop();
        free.is_ok()
    });
    // The UART never fails.
    let _ = Uart(BASE.load(Ordering::Relaxed)).write_fmt(args);
    if locked {
        LOCK.store(false, Ordering::Release);
    }
}

/// Prints a line on the console.
macro_rules! println {
    ($($arg:tt)*) => {
        $crate::console::print(format_args!("{}\n", format_args!($($arg)*)))
    };
}
pub(crate) use println;

struct Uart(u16);

impl Uart {
    fn put(&self, byte: u8) {
        // SAFETY: the UART's registers have no memory effects.
        unsafe {
            while x86::inb(self.0 + LINE_STATUS) & TRANSMIT_EMPTY == 0 {
                hint::spin_loop();
            }
            x86::outb(self.0 + DATA, byte);
        }
    }
}

impl Write for Uart {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        for byte in text.bytes() {
            if byte == b'\n' {
                self.put(b'\r');
            }
            self.put(byte);
        }
        Ok(())
    }
}
