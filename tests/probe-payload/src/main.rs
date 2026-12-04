// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The flat test payload of hv-testvmm's GPA probes (`hv-testvmm --probe`; docs/PLAN.md section
//! 9.4, `child-tests`, `isolation-negative`). It reads and then writes a word at guest-physical
//! addresses above its memory, where hv maps nothing for its partition, even while another
//! partition has memory at the same addresses: every page of the first MiB above its 16 MiB, then
//! the start of every MiB up to 1 GiB. Each access must exit to the VMM, which answers a read with
//! [`ANSWER`] XOR the address, and skips a write. A read that returns anything else reached memory
//! that hv mapped there: the payload says so and exits with status 2. Once every probe is done, it
//! prints their count and exits with status 0.
//!
//! hv-testvmm runs it as it runs child-payload (tests/child-payload): from its first byte, at
//! 1 MiB, in 64-bit mode with interrupts off, with every GiB that memory reaches identity-mapped,
//! so a probe's virtual address is its guest-physical one. It prints the bytes that it writes to
//! port 0xE9, and stops it when it writes its exit status to port 0xF4.

#![no_std]
#![no_main]

use core::arch::{asm, global_asm};
use core::fmt::{self, Write};
use core::panic::PanicInfo;

/// hv-testvmm's console port.
const CONSOLE: u16 = 0xe9;
/// hv-testvmm's exit port.
const EXIT: u16 = 0xf4;
/// The end of the payload's memory, where the probes start: hv-testvmm's probes run it in 16 MiB.
const MEMORY_END: u64 = 16 << 20;
/// The end of the GiB that hv-testvmm's page tables map, where the probes stop.
const MAPPED_END: u64 = 1 << 30;
const PAGE_SIZE: u64 = 0x1000;
const MIB: u64 = 1 << 20;
/// What the VMM answers a probe's read with, XORed with the probe's address (hv-testvmm's
/// `ANSWER`): "PROBE" in ASCII, in bits that no address reaches.
const ANSWER: u64 = 0x5052_4f42_4500_0000;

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
        "probe-payload: probing the GPAs from {MEMORY_END:#x} to {MAPPED_END:#x}"
    );
    for gpa in probes() {
        let seen = read(gpa);
        if seen != ANSWER ^ gpa {
            let _ = writeln!(
                Console,
                "probe-payload: reading GPA {gpa:#x} returned {seen:#x}, not the VMM's answer"
            );
            exit(2);
        }
        write(gpa, seen);
    }
    let count = probes().count();
    let _ = writeln!(
        Console,
        "probe-payload: {count} reads and {count} writes exited to the VMM"
    );
    exit(0)
}

/// The probes' addresses: every page of the first MiB above the memory, then the start of every
/// MiB after it, up to the end of the mapped GiB.
fn probes() -> impl Iterator<Item = u64> {
    let pages = (MEMORY_END..MEMORY_END + MIB).step_by(PAGE_SIZE as usize);
    let mibs = (MEMORY_END + MIB..MAPPED_END).step_by(MIB as usize);
    pages.chain(mibs)
}

/// Reads the word at `gpa` with `mov rax, [rdi]`, the read that hv-testvmm's probes answer.
fn read(gpa: u64) -> u64 {
    let value;
    // SAFETY: hv maps nothing at `gpa` for this partition, so the read exits to the VMM, which
    // answers it in RAX; if hv mapped memory there, the read returns that memory's word, which the
    // caller reports. No Rust reference covers the address.
    unsafe {
        asm!(
            "mov rax, qword ptr [rdi]",
            in("rdi") gpa,
            out("rax") value,
            options(nostack, preserves_flags, readonly),
        );
    }
    value
}

/// Writes `value` to the word at `gpa` with `mov [rdi], rax`, the write that hv-testvmm's probes
/// skip.
fn write(gpa: u64, value: u64) {
    // SAFETY: As for `read`: the write exits to the VMM, which skips it, and no Rust reference
    // covers the address.
    unsafe {
        asm!(
            "mov qword ptr [rdi], rax",
            in("rdi") gpa,
            in("rax") value,
            options(nostack, preserves_flags),
        );
    }
}

#[panic_handler]
fn panic(info: &PanicInfo) -> ! {
    let _ = writeln!(Console, "probe-payload: {info}");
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
