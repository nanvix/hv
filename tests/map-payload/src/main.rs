// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The flat test payload that hv-testvmm's map stress runs (`hv-testvmm --map-stress`;
//! docs/PLAN.md section 9.4, `child-tests`). It reads and then writes the first word of each page
//! of the window, round after round, while the VMM unmaps those pages one at a time and maps them
//! back, from when the payload writes the ready port, after its first round, so that the pages'
//! translations are in use by then. While a page is unmapped, the VMM fills it with a sentinel, and
//! puts the page's own contents back before it maps it again, so reading a sentinel means that a
//! read used the page's translation after its unmap returned: the payload then says so and exits
//! with status 2. Once the VMM sets the stop word, the payload exits with status 0.
//!
//! Before it says so, it probes the stale read (docs/testing.md, "Stale translations in
//! map-stress"): it flags the sentinel's round in its memory at once, so that the VMM keeps the
//! page unmapped, rereads the word for about half a millisecond, again after INVLPG of the page
//! and after a CR3 reload, which drop only what the processor caches of its own linear
//! translations, and then reports the read to a VMM that answers reports. That VMM unmaps another
//! page from the VP's thread, so that hv flushes the VP's CPU for that unmap (INVEPT under VMX)
//! before the VP runs again. A read that still finds the sentinel then used a translation that
//! outlived hv's flush on the VP's CPU: that flush didn't take, or what's below hv kept the
//! translation, which the verdict alone can't tell apart.
//!
//! hv-testvmm runs it as it runs child-payload (tests/child-payload): from its first byte, at
//! 1 MiB, in 64-bit mode with interrupts off, with every GiB that memory reaches identity-mapped,
//! the window included. It prints the bytes that it writes to port 0xE9, and stops it when it
//! writes its exit status to port 0xF4.

#![no_std]
#![no_main]

use core::arch::{asm, global_asm};
use core::fmt::{self, Write};
use core::panic::PanicInfo;

/// hv-testvmm's console port.
const CONSOLE: u16 = 0xe9;
/// hv-testvmm's exit port.
const EXIT: u16 = 0xf4;
/// The port that says that the payload has touched every page (hv-testvmm's `READY_PORT`).
const READY: u16 = 0xf5;
/// The port at which the payload reports the stale read that it flagged in [`STALE_FLAG`]
/// (hv-testvmm's `STALE_PORT`).
const STALE: u16 = 0xf6;
/// The window: its first page's address, its pages, and their size (hv-testvmm's `stress`).
const WINDOW: u64 = 0x200_0000;
const PAGES: u64 = 16;
const PAGE_SIZE: u64 = 0x1000;
/// The stop word, which the VMM sets once its rounds are done.
const STOP: u64 = 0x8000;
/// Where the VMM answers a stale read's report (hv-testvmm's `STALE_ANSWER`): [`ASKED`] from the
/// start if it answers reports, then [`HELD`] if the flagged round still kept its page unmapped
/// and the VMM had hv flush the VP's CPU, or another value if the round had mapped its page again.
const STALE_ANSWER: u64 = 0x8008;
const ASKED: u64 = 1;
const HELD: u64 = 2;
/// Where the payload flags a stale read at once, with the sentinel's round plus 1 (hv-testvmm's
/// `STALE_FLAG`), so that the round keeps its page unmapped until the report.
const STALE_FLAG: u64 = 0x8010;
/// The bits that mark a sentinel, which the payload's own counts never reach; the others are the
/// round that wrote it.
const SENTINEL_MASK: u64 = 0xffff_ff00_0000_0000;
const SENTINEL_TAG: u64 = 0x5e57_1e00_0000_0000;
/// How long the payload rereads a stale word, in TSC ticks: about half a millisecond at 2 GHz.
const PERSIST: u64 = 1 << 20;

// The entry, at the image's first byte (child-payload.ld).
global_asm!(
    ".section .text.entry, \"ax\"",
    ".global _start",
    "_start:",
    "call {main}",
    "ud2",
    main = sym main,
);

extern "C" fn main() -> ! {
    let _ = writeln!(
        Console,
        "map-payload: reading and writing {PAGES} pages that the VMM unmaps and maps again"
    );
    let mut count: u64 = 0;
    loop {
        for page in 0..PAGES {
            let word = word(page);
            // SAFETY: the window is identity-mapped, and no Rust reference covers it; while the
            // VMM has a page unmapped, an access to it exits to the VMM, which runs it again once
            // the page is back.
            let seen = unsafe { word.read_volatile() };
            if is_sentinel(seen) {
                stale(page, seen);
            }
            // SAFETY: as for the read.
            unsafe { word.write_volatile(count) };
            count += 1;
        }
        if count == PAGES {
            out(READY, 0);
        }
        // SAFETY: the stop word is in the payload's memory, which hv-testvmm identity-maps.
        if unsafe { (STOP as *const u64).read_volatile() } != 0 {
            break;
        }
    }
    let _ = writeln!(Console, "map-payload: stopped after {count} writes");
    exit(0)
}

/// The first word of the window's page `page`.
fn word(page: u64) -> *mut u64 {
    (WINDOW + page * PAGE_SIZE) as *mut u64
}

fn is_sentinel(value: u64) -> bool {
    value & SENTINEL_MASK == SENTINEL_TAG
}

/// Reads `word`, which is in the payload's memory or in the window.
fn read(word: *const u64) -> u64 {
    // SAFETY: hv-testvmm identity-maps both, and no Rust reference covers either; a read of an
    // unmapped page of the window exits to the VMM, which runs the payload again once it's back.
    unsafe { word.read_volatile() }
}

fn tsc() -> u64 {
    // SAFETY: RDTSC only reads the time-stamp counter.
    unsafe { core::arch::x86_64::_rdtsc() }
}

/// Probes the stale read of sentinel `seen` from page `page`, says what the probe found, and exits
/// with status 2.
fn stale(page: u64, seen: u64) -> ! {
    let word = word(page);
    // SAFETY: the flag is in the payload's memory, which hv-testvmm identity-maps.
    unsafe { (STALE_FLAG as *mut u64).write_volatile((seen & !SENTINEL_MASK) + 1) };
    let at = tsc();
    // The rereads that still find a sentinel, of those made, until another value or `PERSIST`.
    let (mut reads, mut hits, mut lasted) = (0u64, 0u64, 0u64);
    loop {
        let value = read(word);
        reads += 1;
        if !is_sentinel(value) {
            break;
        }
        hits += 1;
        lasted = tsc().wrapping_sub(at);
        if lasted > PERSIST {
            break;
        }
    }
    // SAFETY: INVLPG only drops what the processor caches of the page's translations.
    unsafe { asm!("invlpg [{}]", in(reg) word, options(nostack, preserves_flags)) };
    let invlpg = read(word);
    // SAFETY: writing CR3 its own value drops what the processor caches of the payload's linear
    // translations, and changes no mapping.
    unsafe {
        asm!(
            "mov {cr3}, cr3",
            "mov cr3, {cr3}",
            cr3 = out(reg) _,
            options(nostack, preserves_flags),
        )
    };
    let cr3 = read(word);
    let verdict = verdict(word, seen);
    let _ = writeln!(
        Console,
        "map-payload: read sentinel {seen:#x} from page {page} after its unmap"
    );
    let _ = writeln!(
        Console,
        "map-payload: stale: {hits} of {reads} rereads over {lasted} TSC ticks still read it; \
         after INVLPG {invlpg:#x}; after a CR3 reload {cr3:#x}; TSC {at}"
    );
    let _ = writeln!(Console, "map-payload: stale: {verdict}");
    exit(2)
}

/// Reports the stale read of sentinel `seen` that the payload flagged, of the page whose first word
/// is `word`, to a VMM that answers reports, which keeps the page unmapped and has hv flush the VP's
/// CPU before the VP runs again, and says whether the read that follows still finds that sentinel.
/// A read that exits reads the page again once it's mapped, perhaps much later, and perhaps on
/// another CPU, so another round's sentinel then doesn't count.
fn verdict(word: *mut u64, seen: u64) -> &'static str {
    let answer = STALE_ANSWER as *const u64;
    if read(answer) != ASKED {
        return "unchecked: the VMM doesn't answer reports";
    }
    out(STALE, 0);
    if read(answer) != HELD {
        return "unchecked: the VMM had mapped the page again";
    }
    if read(word) == seen {
        "it outlived hv's flush on the VP's CPU"
    } else {
        "it was gone after hv's flush on the VP's CPU"
    }
}

#[panic_handler]
fn panic(info: &PanicInfo) -> ! {
    let _ = writeln!(Console, "map-payload: {info}");
    exit(1)
}

/// hv-testvmm's console.
struct Console;

impl Write for Console {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        for byte in text.bytes() {
            out(CONSOLE, byte);
        }
        Ok(())
    }
}

/// Ends the run with `status`.
fn exit(status: u8) -> ! {
    out(EXIT, status);
    // hv-testvmm doesn't run the VP again.
    loop {
        core::hint::spin_loop();
    }
}

fn out(port: u16, value: u8) {
    // SAFETY: hv-testvmm handles the payload's port writes, which touch no memory.
    unsafe {
        asm!("out dx, al", in("dx") port, in("al") value, options(nomem, nostack, preserves_flags))
    };
}
