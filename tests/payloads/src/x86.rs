// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Wrappers over the x86 instructions that the payload uses.

use core::arch::asm;
use core::arch::x86_64::{__cpuid_count, CpuidResult};

/// The CPUID leaf `leaf`, subleaf `subleaf`.
pub fn cpuid(leaf: u32, subleaf: u32) -> CpuidResult {
    __cpuid_count(leaf, subleaf)
}

/// Writes `value` to the I/O port `port`.
///
/// # Safety
///
/// The write must not break the payload's memory safety, as a device's DMA could.
pub unsafe fn outb(port: u16, value: u8) {
    // SAFETY: the caller guarantees the write is harmless; `out` touches no memory itself.
    unsafe { asm!("out dx, al", in("dx") port, in("al") value, options(nomem, nostack)) };
}

/// Reads the I/O port `port`.
///
/// # Safety
///
/// The read must not break the payload's memory safety, as a device's side effects could.
pub unsafe fn inb(port: u16) -> u8 {
    let value: u8;
    // SAFETY: the caller guarantees the read is harmless; `in` touches no memory itself.
    unsafe { asm!("in al, dx", out("al") value, in("dx") port, options(nomem, nostack)) };
    value
}

/// Reads the 32-bit I/O port `port`.
///
/// # Safety
///
/// The read must not break the payload's memory safety, as a device's side effects could.
pub unsafe fn inl(port: u16) -> u32 {
    let value: u32;
    // SAFETY: the caller guarantees the read is harmless; `in` touches no memory itself.
    unsafe { asm!("in eax, dx", out("eax") value, in("dx") port, options(nomem, nostack)) };
    value
}

/// Writes `value` to the 16-bit I/O port `port`.
///
/// # Safety
///
/// The write must not break the payload's memory safety, as a device's DMA could.
pub unsafe fn outw(port: u16, value: u16) {
    // SAFETY: the caller guarantees the write is harmless; `out` touches no memory itself.
    unsafe { asm!("out dx, ax", in("dx") port, in("ax") value, options(nomem, nostack)) };
}

/// Reads the 16-bit I/O port `port`.
///
/// # Safety
///
/// The read must not break the payload's memory safety, as a device's side effects could.
pub unsafe fn inw(port: u16) -> u16 {
    let value: u16;
    // SAFETY: the caller guarantees the read is harmless; `in` touches no memory itself.
    unsafe { asm!("in ax, dx", out("ax") value, in("dx") port, options(nomem, nostack)) };
    value
}

/// Halts the processor until the next interrupt.
pub fn hlt() {
    // SAFETY: `hlt` only pauses the processor; it touches no memory.
    unsafe { asm!("hlt", options(nomem, nostack)) };
}

/// CR2: the linear address of the last #PF.
pub fn cr2() -> u64 {
    let value;
    // SAFETY: reading CR2 has no side effects.
    unsafe { asm!("mov {}, cr2", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}
