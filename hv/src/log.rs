// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's log. Each record is one line on every console and in the log ring: `hv: <message>`, with
//! the level after the prefix unless it's `info`. Records more verbose than the BootInfo's log
//! level are dropped.

use core::fmt::{self, Write};
use core::sync::atomic::{AtomicBool, AtomicU16, AtomicU32, Ordering};

use hv_abi::boot::{Console, LogLevel};
use hv_console::ring::LogRing;
use hv_console::serial;

/// The serial console's I/O port, or 0 for none.
static SERIAL_PORT: AtomicU16 = AtomicU16::new(0);
/// The most verbose level that the log keeps.
static LEVEL: AtomicU32 = AtomicU32::new(LogLevel::INFO.0);

/// The log ring, which only the record that holds `RING_BUSY` touches. Until `smp-bringup` brings
/// locks, only the bootstrap processor logs, and a record that interrupts another one (from an
/// exception or a panic) skips the ring rather than wait.
static mut RING: LogRing = LogRing::empty();
static RING_BUSY: AtomicBool = AtomicBool::new(false);

/// Starts the consoles that `console` configures.
pub fn init(console: &Console) {
    if console.serial_port != 0 {
        // SAFETY: the port comes from hv.toml's `serial` setting, which names a 16550 UART, and
        // only the log uses it.
        unsafe { serial::init(console.serial_port) };
    }
    SERIAL_PORT.store(console.serial_port, Ordering::Relaxed);
    LEVEL.store(console.log_level.0, Ordering::Relaxed);
}

/// Writes a record at `level`, unless the log's level drops it.
pub fn write(level: LogLevel, args: fmt::Arguments<'_>) {
    if level.0 > LEVEL.load(Ordering::Relaxed) {
        return;
    }
    // The record holds the ring until its line ends, so that a record that interrupts it can't
    // land in the middle of its line there.
    let mut consoles = Consoles {
        ring: !RING_BUSY.swap(true, Ordering::Acquire),
    };
    // The consoles never fail, so neither does the record.
    let _ = match level {
        LogLevel::INFO => writeln!(consoles, "hv: {args}"),
        _ => writeln!(consoles, "hv: {}: {args}", name(level)),
    };
    if consoles.ring {
        RING_BUSY.store(false, Ordering::Release);
    }
}

fn name(level: LogLevel) -> &'static str {
    match level {
        LogLevel::ERROR => "error",
        LogLevel::WARN => "warning",
        LogLevel::DEBUG => "debug",
        _ => "trace",
    }
}

/// All the consoles, as one writer of a record; the ring only if the record holds `RING_BUSY`.
struct Consoles {
    ring: bool,
}

impl Write for Consoles {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let port = SERIAL_PORT.load(Ordering::Relaxed);
        if port != 0 {
            // SAFETY: `init` set up the UART at `port`.
            unsafe { serial::write(port, text.as_bytes()) };
        }
        if self.ring {
            let ring = &raw mut RING;
            // SAFETY: the record holds `RING_BUSY`, which makes this the only reference to the
            // ring.
            unsafe { (*ring).write(text.as_bytes()) };
        }
        Ok(())
    }
}

/// Writes an `error` record: `error!("format", args...)`.
macro_rules! error {
    ($($arg:tt)*) => {
        $crate::log::write(::hv_abi::boot::LogLevel::ERROR, format_args!($($arg)*))
    };
}

/// Writes an `info` record: `info!("format", args...)`.
macro_rules! info {
    ($($arg:tt)*) => {
        $crate::log::write(::hv_abi::boot::LogLevel::INFO, format_args!($($arg)*))
    };
}

pub(crate) use {error, info};
