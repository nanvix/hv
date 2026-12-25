// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's log. Each record is one line on every console and in the log ring: `hv: <message>`, with
//! the level after the prefix unless it's `info`. Records more verbose than the BootInfo's log
//! level are dropped, except a `warning!`, which hv keeps for the settings that weaken its
//! protections.
//!
//! Once [`start_persistent`] adopts the persistent log region that hvloader handed over, each
//! record also goes to the region's ring, and the cache lines that it changed go back to memory at
//! once, so that the next boot finds the record after a warm reset, even one that hv doesn't see.
//! The GOP console comes last: a record is back in memory before the screen draws it, so a graphics
//! device that's slow, or takes no more stores, can't cost the next boot that record.
//!
//! After a fatal error, the CPU that reports it takes the ring, the GOP console, and the region
//! over for good ([`take_over`]), so that its report reaches them, and then draws the panic screen
//! ([`panic_screen`]).
//!
//! hv draws on the GOP console only until it hands the screen to the root ([`hand_over_screen`]),
//! whose kernel drives it from then on. Only the panic screen draws there again, once it has taken
//! the screen back.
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
use hv_intrinsics::{cpu, msr};
use hv_smp::lock::{TicketLock, Unconstrained};

use crate::{memory, percpu, stop, tsc};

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
/// `BUSY` holds [`FREE`], the holder's CPU index plus 1, or that value with [`FATAL`] once a fatal
/// error's report has taken the consoles over for good.
static mut RING: LogRing = LogRing::empty();
static mut GOP: Gop = Gop::off();
static BUSY: AtomicU32 = AtomicU32::new(FREE);
/// Whether records go to the GOP console: once it has cleared the screen ([`start_gop`]), so that a
/// fault in its first store doesn't take the fault's report along, and until hv hands the screen to
/// the root ([`hand_over_screen`]). Only a record that holds `BUSY` reads or clears it.
static SCREEN: AtomicBool = AtomicBool::new(false);

/// `BUSY`'s value when no record holds it.
const FREE: u32 = 0;
/// The flag in `BUSY` of a fatal error's report, which holds the consoles for good.
const FATAL: u32 = 1 << 31;

/// The persistent log region's physical address once [`start_persistent`] has adopted it, else 0.
/// Like the log ring, only the record that holds `BUSY` touches the region.
static PERSISTENT: AtomicU64 = AtomicU64::new(0);
/// The stream position up to which the region's log is back in memory: where the last [`flush`]
/// ended. Like the region, only the record that holds `BUSY` touches it.
static FLUSHED: AtomicU64 = AtomicU64::new(0);
/// The size of the cache lines that `clflush` writes back (CPUID.01H:EBX\[15:8\], in 8 bytes), or
/// 0 if the processor has no `clflush`.
static FLUSH_LINE: AtomicU64 = AtomicU64::new(0);

/// How long hv shows the panic screen before it resets the platform, in seconds.
static PANIC_SECONDS: AtomicU16 = AtomicU16::new(0);
/// The panic screen's background, red in the framebuffer's pixel format.
static PANIC_BACKGROUND: AtomicU32 = AtomicU32::new(0);

/// CPUID.01H:EDX\[19\]: the processor has `clflush`.
const CPUID_CLFSH: u32 = 1 << 19;
/// How much of the previous boot's log hv logs again: its last lines within this many bytes.
const PREVIOUS_BYTES: usize = 4096;
/// The mark of the records that log the previous boot's lines again.
const PREVIOUS_MARK: &str = "previous boot";
/// How long a fatal error's report waits for a record on another CPU to end its line, in
/// microseconds, before it takes the consoles over anyway.
const TAKE_OVER_MICROSECONDS: u64 = 1_000_000;
/// How much of the end of the log the panic screen shows, at most, in bytes.
const SCREEN_BYTES: u64 = 4096;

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
    PANIC_SECONDS.store(console.panic_seconds, Ordering::Relaxed);
}

/// Starts the GOP console on `boot`'s framebuffer, which the console clears at once. BootInfo
/// validation must have accepted the framebuffer first: it lies outside the memory that may
/// become RAM, so drawing on it can't overwrite hv's memory. The records before it appear only
/// on the serial console and in the log ring.
pub fn start_gop(boot: &BootInfo) {
    let fb = &boot.framebuffer;
    let red = match fb.format {
        PixelFormat::RGB => 0x0000_00a0,
        PixelFormat::BGR => 0x00a0_0000,
        _ => fb.red_mask,
    };
    PANIC_BACKGROUND.store(red, Ordering::Relaxed);
    let gop = &raw mut GOP;
    // SAFETY: the bootstrap processor calls this between records, before it starts the other CPUs,
    // so nothing else references the GOP console.
    start_on(unsafe { &mut *gop }, fb, boot.entry.identity_end);
    // `Release` keeps the compiler from moving this ahead of the clear's stores: the report of a
    // fault in one of them must find the screen off.
    SCREEN.store(true, Ordering::Release);
}

/// Starts the console `gop` on `framebuffer`, if it's a linear framebuffer within the identity map,
/// which ends at `identity_end`.
fn start_on(gop: &mut Gop, framebuffer: &Framebuffer, identity_end: u64) {
    let fb = framebuffer;
    let color = match fb.format {
        PixelFormat::RGB | PixelFormat::BGR => 0x00ff_ffff,
        PixelFormat::BITMASK => fb.red_mask | fb.green_mask | fb.blue_mask,
        _ => return,
    };
    let Some(end) = fb.memory.base.checked_add(fb.memory.size) else {
        return;
    };
    if fb.memory.size == 0 || !fb.memory.base.is_multiple_of(4) || end > identity_end {
        return;
    }
    // SAFETY: BootInfo validation checked that the framebuffer holds no memory that may become
    // RAM, and its base is 4-byte aligned (checked above). The entry page tables identity-map it,
    // and so do hv's own (paging.rs's segments), so it stays mapped while the log draws on it. Only
    // hv uses it until `hand_over_screen` gives it to the root, and the GOP console stops then
    // (PLAN.md section 4.7). After that, only a fatal error's panic screen draws on it, once
    // `Gop::restart` has taken it back, and the root may still write it then, or may have moved it.
    // That may garble the picture, or send the stores to another device, but the address is outside
    // RAM.
    unsafe {
        gop.start(
            fb.memory.base as *mut u32,
            fb.memory.size as usize,
            fb.width as usize,
            fb.height as usize,
            fb.stride as usize,
            color,
        )
    };
}

/// Adopts the persistent log region `frames`, which BootInfo validation made hv's, if hvloader
/// handed one over. If the region's header checks out, hv first logs the last lines of the previous
/// boot's log there. Then it starts the region over for this boot, copies the records logged so
/// far, and mirrors every later record there. The bootstrap processor calls this before it starts
/// the other CPUs. Returns this boot's number in the region, if there's one.
pub fn start_persistent(frames: Frames) -> Option<u64> {
    if frames.start == frames.end {
        write(
            LogLevel::INFO,
            format_args!("persistent log: none, so the log stays in memory only"),
        );
        return None;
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
    let me = percpu::current().index + 1;
    if BUSY
        .compare_exchange(FREE, me, Ordering::Acquire, Ordering::Relaxed)
        .is_ok()
    {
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
            // The fences are `flush`'s.
            msr::fence();
            for offset in (0..size_of::<Region>() as u64).step_by(line as usize) {
                // SAFETY: the offset lies within the region, which `virt` maps, and `line` is
                // nonzero only if CPUID reports `clflush`.
                unsafe { cpu::clflush(base + offset) };
            }
            msr::fence();
        }
        FLUSHED.store(persistent.log().written(), Ordering::Relaxed);
        PERSISTENT.store(phys, Ordering::Release);
        release(me);
    }
    record.unlock();
    Some(boot)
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

/// Writes the cache lines of the persistent log region at `phys` that changed since the last call
/// back to memory: those of its log's new bytes, and that of its count. They hold the record that
/// calls this, and one that a fatal error cut short before it did. The fences are `frames::ones`':
/// AMD's processors order `clflush` with less than Intel's do.
fn flush(phys: u64) {
    let line = FLUSH_LINE.load(Ordering::Relaxed);
    if line == 0 {
        return;
    }
    // MFENCE: the stores to the lines come before the lines go back.
    msr::fence();
    // SAFETY: the caller holds `BUSY`, which makes this the only reference to the region.
    let end = unsafe { (*mapped::<Region>(phys)).log().written() };
    let base = mapped::<u8>(phys) as u64;
    let capacity = CAPACITY as u64;
    let mut position = FLUSHED
        .load(Ordering::Relaxed)
        .max(end.saturating_sub(capacity));
    while position < end {
        let index = position % capacity;
        let offset = persist::BYTES as u64 + index;
        // SAFETY: the offset lies within the region, which `virt` maps, and `FLUSH_LINE` is
        // nonzero only if CPUID reports `clflush`.
        unsafe { cpu::clflush(base + offset) };
        // On to the next line, but not past the ring's end, where its bytes wrap around.
        position = position.saturating_add((line - offset % line).min(capacity - index));
    }
    // SAFETY: as above.
    unsafe { cpu::clflush(base + persist::WRITTEN as u64) };
    // MFENCE: the lines are in memory before anything that follows, such as the screen's stores.
    msr::fence();
    FLUSHED.store(end, Ordering::Relaxed);
}

/// Takes the log ring, the GOP console, and the persistent log region over for good, for the report
/// of the fatal error that the calling CPU stops hv for. A record on this CPU that the error
/// interrupted never goes on, so the take-over doesn't wait for it, and neither does it for one on
/// a CPU that has stopped for good (`stop`), which the report's kick stops; one on another CPU gets
/// up to a second to end its line, and then the take-over happens anyway: that record then doesn't
/// release them. From then on, the calling CPU's records always reach them, and other CPUs'
/// records only reach the serial console. After that fallback, the report is best-effort: the late
/// record and the report may write the ring, the screen, and the region at once while hv goes down.
/// The take-over then ends the line that a record left unfinished, so that the report starts its
/// own: after the fallback, without reading the ring, the screen, or the region, which the late
/// record may still write.
pub fn take_over() {
    let me = percpu::current().index + 1;
    let taken = tsc::wait(TAKE_OVER_MICROSECONDS, || {
        let owner = BUSY.load(Ordering::Relaxed);
        (owner == FREE || owner == me || stopped(owner))
            && BUSY
                .compare_exchange(owner, me | FATAL, Ordering::Acquire, Ordering::Relaxed)
                .is_ok()
    });
    if !taken {
        BUSY.store(me | FATAL, Ordering::Release);
    }
    end_line(taken);
}

/// Ends the line that a record left unfinished in the log ring, in the persistent log region, or on
/// the GOP console's screen while hv has it, as one that a fatal error interrupts or a stopped CPU
/// never ends does, so that the report starts a line of its own there (`stop::fatal`'s first line),
/// and on the serial console. The caller holds `BUSY` for good; `taken` says whether it got it from a
/// record that won't write again. If not, after the take-over's fallback, that record's CPU may still
/// write, so this ends the line without reading the ring, the screen, or the region first, which at
/// worst leaves an empty line. The serial console, which a record writes first and hv can't read
/// back, always gets a line break. The screen needs its own check: a record reaches it last, so one
/// that was cut there has ended its line everywhere else, and one that was cut before isn't on the
/// screen at all, until the panic screen shows it.
fn end_line(taken: bool) {
    let persistent = PERSISTENT.load(Ordering::Acquire);
    let (ring, gop) = (&raw const RING, &raw mut GOP);
    let (open, drawing) = if taken {
        // SAFETY: the caller got `BUSY` from a record that won't write again, so it holds it alone,
        // which makes these the only references to the ring, to the GOP console, and to the
        // region, which `start_persistent` adopted if `persistent` isn't 0.
        unsafe {
            (
                !ends_line(&*ring)
                    || (persistent != 0 && !ends_line((*mapped::<Region>(persistent)).log())),
                !(*gop).ends_line(),
            )
        }
    } else {
        (true, true)
    };
    let mut consoles = Consoles {
        exclusive: open,
        persistent: if open { persistent } else { 0 },
    };
    // The consoles never fail.
    let _ = consoles.write_str("\n");
    if persistent != 0 {
        flush(persistent);
    }
    if drawing && SCREEN.load(Ordering::Relaxed) {
        // SAFETY: as for each record of the report (`line`), the caller holds `BUSY` for good; after
        // the take-over's fallback, the late record may still draw, which leaves the line break as
        // best-effort as the report (`take_over`).
        unsafe { (*gop).write(b"\n") };
    }
}

/// Whether `ring`'s stream ends a line: it's empty, or its last byte is a line break.
fn ends_line(ring: &LogRing) -> bool {
    let mut last = *b"\n";
    if let Some(position) = ring.written().checked_sub(1) {
        ring.read(position, &mut last, 0);
    }
    last[0] == b'\n'
}

/// Whether the CPU whose index plus 1 is `owner` has stopped for good: its record never goes on.
/// Its flag's release, after the record's last write, makes those writes visible here.
fn stopped(owner: u32) -> bool {
    owner
        .checked_sub(1)
        .and_then(|index| percpu::cpus().get(index as usize))
        .is_some_and(|cpu| cpu.stopped.load(Ordering::Acquire))
}

/// Releases `BUSY` from the record of the CPU whose index plus 1 is `me`, unless a fatal error's
/// report has taken the consoles over meanwhile: they then stay its.
fn release(me: u32) {
    let _ = BUSY.compare_exchange(me, FREE, Ordering::Release, Ordering::Relaxed);
}

/// Hands the GOP console's screen to the root, which hv starts next (PLAN.md section 4.7): a last
/// record says so on every console, and from then on records reach the serial console, the log
/// ring, and the persistent log region, but not the screen. Only a fatal error's panic screen draws
/// on it again, once it has taken it back. The bootstrap processor calls this right before the
/// root's first entry; a second call, or one while hv stops after a fatal error, does nothing.
#[cfg_attr(
    all(feature = "test-root", not(feature = "test-crash")),
    allow(
        dead_code,
        reason = "test roots have no Linux root, which takes the screen, so they keep hv's console"
    )
)]
pub fn hand_over_screen() {
    if stop::stopping() {
        return;
    }
    let record = RECORD.lock();
    if SCREEN.load(Ordering::Relaxed) {
        if LogLevel::INFO.0 <= LEVEL.load(Ordering::Relaxed) {
            line(
                LogLevel::INFO,
                format_args!("the screen is the root's now; hv logs on the serial console"),
            );
        }
        // No other record takes `BUSY` while this one holds the record lock, but one from the NMI
        // handler may hold it for its line, which never waits. A fatal error's report holds it
        // for good, and its panic screen takes the screen back anyway.
        let me = percpu::current().index + 1;
        while BUSY
            .compare_exchange(FREE, me, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            if stop::stopping() {
                record.unlock();
                return;
            }
            cpu::pause();
        }
        SCREEN.store(false, Ordering::Relaxed);
        release(me);
    }
    record.unlock();
}

/// Shows the panic screen on the GOP console, if there's one: the end of the log, whose last
/// records report the fatal error, on a red background, and then when hv resets the platform. Only
/// the CPU that took the consoles over calls it. If hv handed the screen to the root, this takes it
/// back: it repaints every pixel, over whatever the root drew. The fatal path has stopped the other
/// CPUs by then (`stop`), so the root's vCPUs draw no more, unless one of them didn't stop; the
/// serial console and the persistent log region have the report regardless. Returns how long hv
/// shows the screen before the reset, in seconds, if there's one.
pub fn panic_screen() -> Option<u16> {
    let (ring, gop) = (&raw const RING, &raw mut GOP);
    // SAFETY: the calling CPU took the GOP console over for good.
    let gop = unsafe { &mut *gop };
    if !gop.is_on() {
        return None;
    }
    gop.restart(PANIC_BACKGROUND.load(Ordering::Relaxed));
    // SAFETY: the calling CPU took the ring over for good.
    let start = unsafe { (*ring).written() }.saturating_sub(SCREEN_BYTES);
    // The byte before the text, if there's one, tells whether the text starts a line: unless it's a
    // line break, the text's first line is cut off.
    let mut position = start.saturating_sub(1);
    let mut cut = start > 0;
    let mut chunk = [0; 256];
    let mut line_start = true;
    loop {
        // SAFETY: as above.
        let (next, _, length) = unsafe { (*ring).read(position, &mut chunk, 0) };
        if length == 0 {
            break;
        }
        let mut text = &chunk[..length];
        if cut {
            let end = text.iter().position(|&byte| byte == b'\n');
            cut = end.is_none();
            text = end.map_or(&[], |end| &text[end + 1..]);
        }
        if let Some(&last) = text.last() {
            line_start = last == b'\n';
        }
        gop.write(text);
        position = next;
    }
    if !line_start {
        gop.write(b"\n");
    }
    let seconds = PANIC_SECONDS.load(Ordering::Relaxed);
    // The footer goes on the row after the text. It's short enough for 40 columns (640 pixels),
    // and clipped on a narrower screen rather than wrapped, so it scrolls nothing away.
    let _ = write!(Screen(gop), "hv stopped; resetting in {seconds} s");
    // Only the serial console says that the screen is whole, for whoever watches it, such as a
    // test harness that then dumps the screen.
    let mut serial = Consoles {
        exclusive: false,
        persistent: 0,
    };
    let _ = writeln!(
        serial,
        "hv: panic screen shown; the platform resets in {seconds} seconds"
    );
    Some(seconds)
}

/// The GOP console, as the writer of the panic screen's last line, which it clips at the row's
/// end.
struct Screen<'a>(&'a mut Gop);

impl Write for Screen<'_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0.write_clipped(text.as_bytes());
        Ok(())
    }
}

/// Writes a record at `level`, unless the log's level drops it, as `write_unfiltered` does.
pub fn write(level: LogLevel, args: fmt::Arguments<'_>) {
    if level.0 > LEVEL.load(Ordering::Relaxed) {
        return;
    }
    write_unfiltered(level, args);
}

/// Writes a record at `level` whatever the log's level. The record waits for the one that another
/// CPU is writing, unless hv is stopping after a fatal error or the record comes from the NMI
/// handler.
pub fn write_unfiltered(level: LogLevel, args: fmt::Arguments<'_>) {
    if stop::stopping() || percpu::current().in_nmi.load(Ordering::Relaxed) {
        line(level, args);
    } else {
        let record = RECORD.lock();
        line(level, args);
        record.unlock();
    }
}

/// Writes the record's line to the consoles, and draws it on the screen once it's in the ring and,
/// back in memory, in the region.
fn line(level: LogLevel, args: fmt::Arguments<'_>) {
    // The record holds the ring, the GOP console, and the region until its line ends, so that a
    // record that interrupts it can't land in the middle of its line there. The CPU that reports a
    // fatal error holds them for good.
    let me = percpu::current().index + 1;
    let fatal = BUSY.load(Ordering::Acquire) == me | FATAL;
    let exclusive = fatal
        || BUSY
            .compare_exchange(FREE, me, Ordering::Acquire, Ordering::Relaxed)
            .is_ok();
    let persistent = if exclusive {
        PERSISTENT.load(Ordering::Acquire)
    } else {
        0
    };
    let ring = &raw const RING;
    // SAFETY: the record holds `BUSY`, which makes this the only reference to the ring.
    let start = exclusive.then(|| unsafe { (*ring).written() });
    let mut consoles = Consoles {
        exclusive,
        persistent,
    };
    // The consoles never fail, so neither does the record.
    let _ = match level {
        LogLevel::INFO => writeln!(consoles, "hv: {args}"),
        _ => writeln!(consoles, "hv: {}: {args}", name(level)),
    };
    if persistent != 0 {
        flush(persistent);
    }
    if let Some(start) = start {
        draw(start);
    }
    if exclusive && !fatal {
        release(me);
    }
}

/// Draws what the log ring holds from stream position `position` on, while hv has the screen. The
/// caller holds `BUSY`. Of a record longer than the ring, that's the end, which fills any screen: the
/// console has fewer cells than the ring has bytes.
fn draw(mut position: u64) {
    if !SCREEN.load(Ordering::Relaxed) {
        return;
    }
    let (ring, gop) = (&raw const RING, &raw mut GOP);
    let mut chunk = [0; 256];
    loop {
        // SAFETY: the caller holds `BUSY`, which makes this the only reference to the ring.
        let (next, _, length) = unsafe { (*ring).read(position, &mut chunk, 0) };
        if length == 0 {
            return;
        }
        // SAFETY: as above, for the GOP console.
        unsafe { (*gop).write(&chunk[..length]) };
        position = next;
    }
}

/// Runs `f` on the log ring between two records: it takes its turn with the records that other
/// CPUs write, and holds the ring as a record does, so that none writes to it meanwhile. Not for
/// the NMI handler or a fatal error's report.
pub fn with_ring<R>(f: impl FnOnce(&LogRing) -> R) -> R {
    let record = RECORD.lock();
    let me = percpu::current().index + 1;
    // A record that doesn't take turns may hold the ring, on another CPU: it lets go at the end of
    // its line. After a fatal error, BUSY stays the reporting CPU's, which resets the platform.
    while BUSY
        .compare_exchange(FREE, me, Ordering::Acquire, Ordering::Relaxed)
        .is_err()
    {
        hv_intrinsics::cpu::pause();
    }
    let ring = &raw const RING;
    // SAFETY: this holds `BUSY`, which makes this the only reference to the ring.
    let result = f(unsafe { &*ring });
    release(me);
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

/// The serial console, the ring, and the persistent log region, as one writer of a record; the ring
/// and the region only if the record holds `BUSY`. The GOP console draws the record from the ring
/// ([`draw`]).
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
            let ring = &raw mut RING;
            // SAFETY: the record holds `BUSY`, which makes this the only reference to the ring.
            unsafe { (*ring).write(text.as_bytes()) };
        }
        if self.persistent != 0 {
            // SAFETY: the record holds `BUSY`, which makes this the only reference to the region,
            // which `start_persistent` adopted.
            let region = unsafe { &mut *mapped::<Region>(self.persistent) };
            // After the take-over's fallback, a late record may set the region's count back. This
            // text then replaces bytes that `flush` is done with.
            FLUSHED.fetch_min(region.log().written(), Ordering::Relaxed);
            region.write(text.as_bytes());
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

/// Writes a `warning` record whatever the log's level, for a setting that weakens hv's protections,
/// such as an unsafe one in `hv.toml`: `warning!("format", args...)`.
macro_rules! warning {
    ($($arg:tt)*) => {
        $crate::log::write_unfiltered(::hv_abi::boot::LogLevel::WARN, format_args!($($arg)*))
    };
}

pub(crate) use {error, info, warning};
