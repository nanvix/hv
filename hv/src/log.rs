// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's log. Each record is one line on every console and in the log ring: `hv: <message>`, with
//! the level after the prefix unless it's `info`. Records more verbose than the BootInfo's log
//! level are dropped.
//!
//! Once [`start_persistent`] adopts the persistent log region that hvloader handed over, each
//! record also goes to the region's ring, and the cache lines that it changed go back to memory at
//! once, so that the next boot finds the record after a warm reset, even one that hv doesn't see.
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
use core::str;
use core::sync::atomic::{AtomicBool, AtomicU16, AtomicU32, AtomicU64, Ordering};

use hv_abi::boot::{BootInfo, Framebuffer, LogLevel, PAGE_SIZE, PERSISTENT_LOG_PAGES, PixelFormat};
use hv_boot::info::Frames;
use hv_console::gop::Gop;
use hv_console::persist::{self, Region};
use hv_console::ring::{CAPACITY, LogRing};
use hv_console::serial;
use hv_intrinsics::cpu;
use hv_smp::lock::{TicketLock, Unconstrained};

use crate::{memory, percpu, stop};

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

/// The persistent log region's physical address once [`start_persistent`] has adopted it, else 0.
/// Like the log ring, only the record that holds `BUSY` touches the region.
static PERSISTENT: AtomicU64 = AtomicU64::new(0);
/// The size of the cache lines that `clflush` writes back (CPUID.01H:EBX\[15:8\], in 8 bytes), or
/// 0 if the processor has no `clflush`.
static FLUSH_LINE: AtomicU64 = AtomicU64::new(0);

/// CPUID.01H:EDX\[19\]: the processor has `clflush`.
const CPUID_CLFSH: u32 = 1 << 19;
/// How much of the previous boot's log hv logs again: its last lines within this many bytes.
const PREVIOUS_BYTES: usize = 4096;
/// The mark of the records that log the previous boot's lines again.
const PREVIOUS_MARK: &str = "previous boot";

const _: () = assert!(persist::PAGES as u64 == PERSISTENT_LOG_PAGES);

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

/// Adopts the persistent log region `frames`, which BootInfo validation made hv's, if hvloader
/// handed one over. If the region's header checks out, hv first logs the last lines of the previous
/// boot's log there. Then it starts the region over for this boot, copies the records logged so
/// far, and mirrors every later record there. The bootstrap processor calls this before it starts
/// the other CPUs.
pub fn start_persistent(frames: Frames) {
    if frames.start == frames.end {
        write(
            LogLevel::INFO,
            format_args!("persistent log: none, so the log stays in memory only"),
        );
        return;
    }
    let phys = frames.start * PAGE_SIZE;
    // SAFETY: validation made the region hv's RAM, which `virt` maps, and found it large enough;
    // nothing else references it yet. Any bytes are a valid `Region`, whose fields are integers.
    let persistent = unsafe { &mut *mapped::<Region>(phys) };
    let boot = match persistent.boot() {
        Some(previous) => {
            let boot = previous.wrapping_add(1);
            write(
                LogLevel::INFO,
                format_args!("persistent log: boot {boot}; boot {previous} ended with:"),
            );
            replay(persistent);
            boot
        }
        None => {
            write(
                LogLevel::INFO,
                format_args!("persistent log: boot 0, with no log from a previous boot"),
            );
            0
        }
    };
    // `clflush` is optional. Without it, records still reach the region, but stay in the caches
    // until the processor evicts them, so a reset that hv doesn't see may lose the last ones.
    let leaf = cpu::cpuid(1, 0);
    let reported = ((u64::from(leaf.ebx) >> 8) & 0xff) * 8;
    let line = if leaf.edx & CPUID_CLFSH == 0 {
        0
    } else if reported == 0 {
        64
    } else {
        reported
    };
    FLUSH_LINE.store(line, Ordering::Relaxed);
    if line == 0 {
        write(
            LogLevel::WARN,
            format_args!("persistent log: the processor has no clflush"),
        );
    }
    let record = RECORD.lock();
    if !BUSY.swap(true, Ordering::Acquire) {
        persistent.restart(boot);
        let ring = &raw const RING;
        let mut chunk = [0; 256];
        let mut position = 0;
        loop {
            // SAFETY: this holds `BUSY`, which makes this the only reference to the ring.
            let (next, _, length) = unsafe { (*ring).read(position, &mut chunk, 0) };
            if length == 0 {
                break;
            }
            persistent.write(&chunk[..length]);
            position = next;
        }
        let base = mapped::<u8>(phys) as u64;
        if line != 0 {
            for offset in (0..size_of::<Region>() as u64).step_by(line as usize) {
                // SAFETY: the offset lies within the region, which `virt` maps.
                unsafe { cpu::clflush(base + offset) };
            }
        }
        PERSISTENT.store(phys, Ordering::Release);
        BUSY.store(false, Ordering::Release);
    }
    record.unlock();
}

/// Logs the last lines of the previous boot's log, which `region` holds, as records of this boot.
/// Each is marked as such and made printable, since the region is untrusted, so that none can pass
/// for a record of this boot; lines that this mark already starts aren't logged again.
fn replay(region: &Region) {
    let log = region.log();
    let mut text = [0; PREVIOUS_BYTES + 1];
    let start = log.written().saturating_sub(PREVIOUS_BYTES as u64);
    // The byte before the text, if there's one, tells whether the text starts a line.
    let (_, _, length) = log.read(start.saturating_sub(1), &mut text, 0);
    let mut text = &mut text[..length];
    if start > 0 {
        // Unless that byte is a line break, the text's first line is cut off.
        text = match text.iter().position(|&byte| byte == b'\n') {
            Some(end) => &mut text[end + 1..],
            None => &mut [],
        };
    }
    persist::make_printable(text);
    for line in text.split(|&byte| byte == b'\n') {
        let line = line.strip_prefix(b"hv: ").unwrap_or(line);
        // A line keeps the level that the previous boot logged it at, so that the log's level
        // filters it as it would have then: the previous boot's errors show even at `error`.
        let (level, line) = LEVELS
            .iter()
            .find_map(|&(level, prefix)| Some((level, line.strip_prefix(prefix)?)))
            .unwrap_or((LogLevel::INFO, line));
        if line.is_empty() || line.starts_with(PREVIOUS_MARK.as_bytes()) {
            continue;
        }
        // `make_printable` left only ASCII, which is UTF-8.
        let line = str::from_utf8(line).unwrap_or("?");
        write(level, format_args!("{PREVIOUS_MARK}: {line}"));
    }
}

/// The levels that a record names after `hv: `, which `info` records leave out.
const LEVELS: [(LogLevel, &[u8]); 4] = [
    (LogLevel::ERROR, b"error: "),
    (LogLevel::WARN, b"warning: "),
    (LogLevel::DEBUG, b"debug: "),
    (LogLevel::TRACE, b"trace: "),
];

/// The persistent log region at the physical address `phys`, as a pointer to `T`.
fn mapped<T>(phys: u64) -> *mut T {
    memory::virt(phys).cast()
}

/// Writes the cache lines of the persistent log region at `phys` that a record changed back to
/// memory: those of its log's bytes from stream position `start` on, and that of its count.
fn flush(phys: u64, start: u64) {
    let line = FLUSH_LINE.load(Ordering::Relaxed);
    if line == 0 {
        return;
    }
    // SAFETY: the caller holds `BUSY`, which makes this the only reference to the region.
    let end = unsafe { (*mapped::<Region>(phys)).log().written() };
    let base = mapped::<u8>(phys) as u64;
    let capacity = CAPACITY as u64;
    let mut position = start.max(end.saturating_sub(capacity));
    while position < end {
        let index = position % capacity;
        let offset = persist::BYTES as u64 + index;
        // SAFETY: the offset lies within the region, which `virt` maps.
        unsafe { cpu::clflush(base + offset) };
        // On to the next line, but not past the ring's end, where its bytes wrap around.
        position = position.saturating_add((line - offset % line).min(capacity - index));
    }
    // SAFETY: as above.
    unsafe { cpu::clflush(base + persist::WRITTEN as u64) };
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
    let exclusive = !BUSY.swap(true, Ordering::Acquire);
    let persistent = if exclusive {
        PERSISTENT.load(Ordering::Acquire)
    } else {
        0
    };
    // SAFETY: the record holds `BUSY`, which makes this the only reference to the region.
    let start =
        (persistent != 0).then(|| unsafe { (*mapped::<Region>(persistent)).log().written() });
    let mut consoles = Consoles {
        exclusive,
        persistent,
    };
    // The consoles never fail, so neither does the record.
    let _ = match level {
        LogLevel::INFO => writeln!(consoles, "hv: {args}"),
        _ => writeln!(consoles, "hv: {}: {args}", name(level)),
    };
    if let Some(start) = start {
        flush(persistent, start);
    }
    if exclusive {
        BUSY.store(false, Ordering::Release);
    }
}

/// Runs `f` on the log ring between two records: it takes its turn with the records that other
/// CPUs write, and holds the ring as a record does, so that none writes to it meanwhile. Not for
/// the NMI handler or a fatal error's report.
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

/// All the consoles, as one writer of a record; the ring, the GOP console, and the persistent log
/// region only if the record holds `BUSY`.
struct Consoles {
    exclusive: bool,
    /// The persistent log region's physical address, if the record holds `BUSY` and hv has
    /// adopted one, else 0.
    persistent: u64,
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
        if self.persistent != 0 {
            // SAFETY: the record holds `BUSY`, which makes this the only reference to the region,
            // which `start_persistent` adopted.
            unsafe { (*mapped::<Region>(self.persistent)).write(text.as_bytes()) };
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
