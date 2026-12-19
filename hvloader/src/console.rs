// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hvloader's console lines: on the firmware's console, as uefi's `println!` prints them, and kept
//! for `hvloader.log` in the boot's directory (docs/bare-metal.md, "Unattended runs"), in ASCII.

use alloc::vec::Vec;
use core::fmt::{self, Write};
use core::sync::atomic::{AtomicU8, AtomicUsize, Ordering};

/// The most bytes of lines that hvloader keeps, many times what a boot prints.
const KEPT: usize = 16 << 10;

static LINES: [AtomicU8; KEPT] = [const { AtomicU8::new(0) }; KEPT];
static LEN: AtomicUsize = AtomicUsize::new(0);

/// Prints a line, and keeps it.
macro_rules! println {
    ($($arg:tt)*) => {
        $crate::console::line(format_args!($($arg)*))
    };
}
pub(crate) use println;

pub fn line(args: fmt::Arguments) {
    uefi::println!("{args}");
    let _ = writeln!(Keep, "{args}");
}

/// The lines kept so far.
pub fn lines() -> Vec<u8> {
    let len = LEN.load(Ordering::Relaxed);
    LINES[..len]
        .iter()
        .map(|byte| byte.load(Ordering::Relaxed))
        .collect()
}

/// Appends to the kept lines, with `?` for any byte that isn't ASCII, until they're full.
struct Keep;

impl Write for Keep {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        for byte in text.bytes() {
            let len = LEN.load(Ordering::Relaxed);
            let Some(slot) = LINES.get(len) else { break };
            slot.store(if byte.is_ascii() { byte } else { b'?' }, Ordering::Relaxed);
            LEN.store(len + 1, Ordering::Relaxed);
        }
        Ok(())
    }
}
