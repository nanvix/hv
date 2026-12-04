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
/// The window: its first page's address, its pages, and their size (hv-testvmm's `stress`).
const WINDOW: u64 = 0x200_0000;
const PAGES: u64 = 16;
const PAGE_SIZE: u64 = 0x1000;
/// The stop word, which the VMM sets once its rounds are done.
const STOP: u64 = 0x8000;
/// The bits that mark a sentinel, which the payload's own counts never reach.
const SENTINEL_MASK: u64 = 0xffff_ff00_0000_0000;
const SENTINEL_TAG: u64 = 0x5e57_1e00_0000_0000;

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
            let word = (WINDOW + page * PAGE_SIZE) as *mut u64;
            // SAFETY: the window is identity-mapped, and no Rust reference covers it; while the
            // VMM has a page unmapped, an access to it exits to the VMM, which runs it again once
            // the page is back.
            let seen = unsafe { word.read_volatile() };
            if seen & SENTINEL_MASK == SENTINEL_TAG {
                let _ = writeln!(
                    Console,
                    "map-payload: read sentinel {seen:#x} from page {page} after its unmap"
                );
                exit(2);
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
