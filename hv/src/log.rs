// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's log. Each record is one line on every console and in the log ring: `hv: <message>`, with
//! the level after the prefix unless it's `info`. Records more verbose than the BootInfo's log
//! level are dropped.
//!
//! CPUs write their records one at a time, through a ticket lock, so their lines don't interleave.
//! The records that may have interrupted the lock's holder on their own CPU skip the lock, and may
//! interleave with another CPU's instead:
//! - a fatal error's report, for an exception (#MC included) or a panic, since the CPU that holds
//!   the lock may be the one that failed;
//! - a record from the NMI handler.
//!
//! No other handler logs.

use core::fmt::{self, Write};
use core::sync::atomic::{AtomicBool, AtomicU16, AtomicU32, Ordering};

use hv_abi::boot::{BootInfo, Framebuffer, LogLevel, PixelFormat};
use hv_console::gop::Gop;
use hv_console::ring::LogRing;
use hv_console::serial;
use hv_smp::lock::{TicketLock, Unconstrained};

use crate::{percpu, stop};

/// The serial console's I/O port, or 0 for none.
static SERIAL_PORT: AtomicU16 = AtomicU16::new(0);
/// The most verbose level that the log keeps.
static LEVEL: AtomicU32 = AtomicU32::new(LogLevel::INFO.0);

/// The lock that a record holds while it writes its line.
static RECORD: TicketLock<(), Unconstrained> = TicketLock::new(());

/// The log ring and the GOP console, which only the record that holds `BUSY` touches, for its
/// whole line. Records take turns through `RECORD`, so two want `BUSY` at once only when one that
/// doesn't take turns (a fatal error's report, or a record from the NMI handler) interrupts another
/// or runs beside it. The one that finds it taken skips the ring and the console rather than wait.
static mut RING: LogRing = LogRing::empty();
static mut GOP: Option<Gop> = None;
static BUSY: AtomicBool = AtomicBool::new(false);

/// Starts the serial console and the log level that `boot` configures. The GOP console waits for
/// [`start_gop`].
pub fn init(boot: &BootInfo) {
    let console = &boot.console;
    if console.serial_port != 0 {
        // SAFETY: the port comes from hv.toml's `serial` setting, which names a 16550 UART, and
        // only the log uses it.
        unsafe { serial::init(console.serial_port) };
    }
    SERIAL_PORT.store(console.serial_port, Ordering::Relaxed);
    LEVEL.store(console.log_level.0, Ordering::Relaxed);
}

/// Starts the GOP console on `boot`'s framebuffer, which the console clears at once. BootInfo
/// validation must have accepted the framebuffer first: it lies outside the memory that may
/// become RAM, so drawing on it can't overwrite hv's memory. The records before it appear only
/// on the serial console and in the log ring.
pub fn start_gop(boot: &BootInfo) {
    let gop = gop(&boot.framebuffer, boot.entry.identity_end);
    // SAFETY: the bootstrap processor calls this between records, before it starts the other CPUs,
    // so nothing else references the GOP console.
    unsafe { GOP = gop };
}

/// A text console on `framebuffer`, if it's a linear framebuffer within the identity map, which
/// ends at `identity_end`.
fn gop(framebuffer: &Framebuffer, identity_end: u64) -> Option<Gop> {
    let fb = framebuffer;
    let color = match fb.format {
        PixelFormat::RGB | PixelFormat::BGR => 0x00ff_ffff,
        PixelFormat::BITMASK => fb.red_mask | fb.green_mask | fb.blue_mask,
        _ => return None,
    };
    let end = fb.memory.base.checked_add(fb.memory.size)?;
    if fb.memory.size == 0 || !fb.memory.base.is_multiple_of(4) || end > identity_end {
        return None;
    }
    // SAFETY: BootInfo validation checked that the framebuffer holds no memory that may become
    // RAM, and the entry page tables identity-map it; after ExitBootServices, only hv uses it, and
    // only through the log.
    unsafe {
        Gop::new(
            fb.memory.base as *mut u32,
            fb.memory.size as usize,
            fb.width as usize,
            fb.height as usize,
            fb.stride as usize,
            color,
        )
    }
}

/// Writes a record at `level`, unless the log's level drops it. The record waits for the one that
/// another CPU is writing, unless hv is stopping after a fatal error or the record comes from the
/// NMI handler.
pub fn write(level: LogLevel, args: fmt::Arguments<'_>) {
    if level.0 > LEVEL.load(Ordering::Relaxed) {
        return;
    }
    if stop::stopping() || percpu::current().in_nmi.load(Ordering::Relaxed) {
        line(level, args);
    } else {
        let record = RECORD.lock();
        line(level, args);
        record.unlock();
    }
}

/// Writes the record's line to the consoles.
fn line(level: LogLevel, args: fmt::Arguments<'_>) {
    // The record holds the ring and the GOP console until its line ends, so that a record that
    // interrupts it can't land in the middle of its line there.
    let mut consoles = Consoles {
        exclusive: !BUSY.swap(true, Ordering::Acquire),
    };
    // The consoles never fail, so neither does the record.
    let _ = match level {
        LogLevel::INFO => writeln!(consoles, "hv: {args}"),
        _ => writeln!(consoles, "hv: {}: {args}", name(level)),
    };
    if consoles.exclusive {
        BUSY.store(false, Ordering::Release);
    }
}

/// Runs `f` on the log ring between two records: it takes its turn with the records that other
/// CPUs write, and holds the ring as a record does, so that none writes to it meanwhile. Not for
/// the NMI handler or a fatal error's report.
#[allow(
    dead_code,
    reason = "the hypercall hookup, next on world-switch/integration, uses it"
)]
pub fn with_ring<R>(f: impl FnOnce(&LogRing) -> R) -> R {
    let record = RECORD.lock();
    // A record that doesn't take turns may hold the ring, on another CPU: it lets go at the end of
    // its line.
    while BUSY.swap(true, Ordering::Acquire) {
        hv_intrinsics::cpu::pause();
    }
    let ring = &raw const RING;
    // SAFETY: this holds `BUSY`, which makes this the only reference to the ring.
    let result = f(unsafe { &*ring });
    BUSY.store(false, Ordering::Release);
    record.unlock();
    result
}

fn name(level: LogLevel) -> &'static str {
    match level {
        LogLevel::ERROR => "error",
        LogLevel::WARN => "warning",
        LogLevel::DEBUG => "debug",
        _ => "trace",
    }
}

/// All the consoles, as one writer of a record; the ring and the GOP console only if the record
/// holds `BUSY`.
struct Consoles {
    exclusive: bool,
}

impl Write for Consoles {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let port = SERIAL_PORT.load(Ordering::Relaxed);
        if port != 0 {
            // SAFETY: `init` set up the UART at `port`.
            unsafe { serial::write(port, text.as_bytes()) };
        }
        if self.exclusive {
            let (ring, gop) = (&raw mut RING, &raw mut GOP);
            // SAFETY: the record holds `BUSY`, which makes these the only references to the ring
            // and the GOP console.
            unsafe {
                (*ring).write(text.as_bytes());
                if let Some(gop) = &mut *gop {
                    gop.write(text.as_bytes());
                }
            }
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
