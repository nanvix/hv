//! COM1 logging shared by all CPUs (port I/O works on the BSP and on the APs).

use core::fmt::{self, Write};
use core::sync::atomic::{AtomicBool, Ordering};

use crate::x86::{inb, outb};

const COM1: u16 = 0x3f8;

static LOCK: AtomicBool = AtomicBool::new(false);

struct Com1;

impl Write for Com1 {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        for b in s.bytes() {
            let mut spins = 0u32;
            // SAFETY: COM1 belongs to the probe; QEMU's UART takes a byte whenever THR is empty.
            unsafe {
                while inb(COM1 + 5) & 0x20 == 0 && spins < 1_000_000 {
                    spins += 1;
                    core::hint::spin_loop();
                }
                outb(COM1, b);
            }
        }
        Ok(())
    }
}

pub fn print(args: fmt::Arguments) {
    while LOCK
        .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
        .is_err()
    {
        core::hint::spin_loop();
    }
    let _ = Com1.write_fmt(args);
    LOCK.store(false, Ordering::Release);
}

#[macro_export]
macro_rules! log {
    ($($arg:tt)*) => {
        $crate::serial::print(format_args!("{}\n", format_args!($($arg)*)))
    };
}
