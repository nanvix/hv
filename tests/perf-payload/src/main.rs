// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The exit-latency microbenchmarks' payload (docs/perf.md), which `hv-testvmm --bench` runs in a
//! child partition. It times each operation below [`SAMPLES`] times, after [`WARMUP`] untimed
//! runs, in TSC cycles, and prints a line for each:
//! `perf: <metric> n=<samples> median=<cycles> p99=<cycles> unit=tsc`.
//!
//! - `tsc`: nothing, so the timing's own cost, which the other metrics include;
//! - `cpuid`: CPUID leaf 0, which hv answers from the VP's CPUID table;
//! - `pio`: an OUT to [`BENCH_PORT`], which exits to the VMM;
//! - `mmio`: a write to [`BENCH_MMIO`], a guest page that no memory backs, which exits to the VMM.
//!
//! hv-testvmm runs it as it runs child-payload (tests/child-payload): from its first byte, at
//! 1 MiB, in 64-bit mode with identity page tables for the first GiB, interrupts off, and the stack
//! at the top of memory. It prints the bytes that it writes to port 0xE9, and stops it when it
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
/// The port whose writes `hv-testvmm --bench` completes, doing nothing else with them.
const BENCH_PORT: u16 = 0xe0;
/// The guest page whose writes `hv-testvmm --bench` completes: the first GiB's last, which the
/// page tables map, and which no memory backs.
const BENCH_MMIO: u64 = 0x3fff_f000;
/// The untimed runs of an operation, before its samples.
const WARMUP: usize = 256;
/// The timed runs of an operation.
const SAMPLES: usize = 4096;

// The entry, at the image's first byte (perf-payload.ld).
global_asm!(
    ".section .text.entry, \"ax\"",
    ".global _start",
    "_start:",
    "call {main}",
    "ud2",
    main = sym main,
);

extern "C" fn main() -> ! {
    bench("tsc", || {});
    bench("cpuid", cpuid);
    bench("pio", || out(BENCH_PORT, 0));
    bench("mmio", mmio);
    exit(0)
}

#[panic_handler]
fn panic(info: &PanicInfo) -> ! {
    let _ = writeln!(Console, "perf-payload: {info}");
    exit(1)
}

/// Times `operation` [`SAMPLES`] times, after [`WARMUP`] untimed runs, and prints the median and
/// the 99th percentile of its cycles.
fn bench(metric: &str, mut operation: impl FnMut()) {
    let mut cycles = [0u64; SAMPLES];
    for _ in 0..WARMUP {
        operation();
    }
    for sample in &mut cycles {
        let start = start();
        operation();
        *sample = end().wrapping_sub(start);
    }
    cycles.sort_unstable();
    let (median, p99) = (cycles[SAMPLES / 2], cycles[SAMPLES * 99 / 100]);
    let _ = writeln!(
        Console,
        "perf: {metric} n={SAMPLES} median={median} p99={p99} unit=tsc"
    );
}

/// The TSC, once every earlier instruction has completed, before any later one starts.
fn start() -> u64 {
    let (low, high): (u32, u32);
    // SAFETY: LFENCE and RDTSC only order execution and read the time-stamp counter.
    unsafe {
        asm!(
            "lfence",
            "rdtsc",
            "lfence",
            out("eax") low,
            out("edx") high,
            options(nomem, nostack, preserves_flags),
        )
    };
    u64::from(high) << 32 | u64::from(low)
}

/// The TSC, once every earlier instruction has completed.
fn end() -> u64 {
    let (low, high): (u32, u32);
    // SAFETY: As in `start`.
    unsafe {
        asm!(
            "lfence",
            "rdtsc",
            out("eax") low,
            out("edx") high,
            options(nomem, nostack, preserves_flags),
        )
    };
    u64::from(high) << 32 | u64::from(low)
}

/// CPUID leaf 0.
fn cpuid() {
    // SAFETY: CPUID only writes its four registers; RBX, which LLVM reserves, is saved around it.
    unsafe {
        asm!(
            "mov {rbx}, rbx",
            "cpuid",
            "mov rbx, {rbx}",
            rbx = out(reg) _,
            inout("eax") 0u32 => _,
            inout("ecx") 0u32 => _,
            out("edx") _,
            options(nomem, nostack, preserves_flags),
        )
    };
}

/// A write to [`BENCH_MMIO`], as `mov [rdi], eax`: the encoding that hv-testvmm completes.
fn mmio() {
    // SAFETY: No memory backs the page: the write exits to the VMM, which completes it.
    unsafe {
        asm!(
            "mov dword ptr [rdi], eax",
            in("rdi") BENCH_MMIO,
            in("eax") 0u32,
            options(nostack, preserves_flags),
        )
    };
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
