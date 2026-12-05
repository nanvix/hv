// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Wrappers over the x86 instructions that the payload uses.

use core::arch::asm;
use core::arch::x86_64::{__cpuid_count, CpuidResult};
use core::sync::atomic::{AtomicBool, Ordering};

/// The vendors whose processors take hypercalls through VMMCALL, since VMCALL raises #UD there
/// (docs/abi.md, "Calling convention"): AMD's and Hygon's, where hv runs its guests with SVM.
const VMMCALL_VENDORS: [[u32; 3]; 2] = [vendor(b"AuthenticAMD"), vendor(b"HygonGenuine")];

/// Whether hypercalls execute VMMCALL rather than VMCALL, as [`choose_hypercall`] chose.
static VMMCALL: AtomicBool = AtomicBool::new(false);

/// The CPUID leaf `leaf`, subleaf `subleaf`.
pub fn cpuid(leaf: u32, subleaf: u32) -> CpuidResult {
    __cpuid_count(leaf, subleaf)
}

/// CPUID leaf 0's EBX, EDX, and ECX on the processors whose vendor string is `name`.
const fn vendor(name: &[u8; 12]) -> [u32; 3] {
    [
        u32::from_le_bytes([name[0], name[1], name[2], name[3]]),
        u32::from_le_bytes([name[4], name[5], name[6], name[7]]),
        u32::from_le_bytes([name[8], name[9], name[10], name[11]]),
    ]
}

/// Chooses the instruction that hypercalls execute, from the CPU's vendor. The BSP calls it once,
/// as it starts, before any case runs.
pub fn choose_hypercall() {
    let leaf = cpuid(0, 0);
    let vmmcall = VMMCALL_VENDORS.contains(&[leaf.ebx, leaf.edx, leaf.ecx]);
    VMMCALL.store(vmmcall, Ordering::Relaxed);
}

/// Whether hypercalls execute VMMCALL rather than VMCALL.
pub fn vmmcall() -> bool {
    VMMCALL.load(Ordering::Relaxed)
}

/// Writes `value` to the I/O port `port`.
///
/// # Safety
///
/// The write must not break the payload's memory safety, as a device's DMA could.
pub unsafe fn outb(port: u16, value: u8) {
    // SAFETY: the caller guarantees the write is harmless; `out` touches no memory itself.
    unsafe {
        asm!("out dx, al", in("dx") port, in("al") value, options(nomem, nostack, preserves_flags))
    };
}

/// Reads the I/O port `port`.
///
/// # Safety
///
/// The read must not break the payload's memory safety, as a device's side effects could.
pub unsafe fn inb(port: u16) -> u8 {
    let value: u8;
    // SAFETY: the caller guarantees the read is harmless; `in` touches no memory itself.
    unsafe {
        asm!("in al, dx", out("al") value, in("dx") port, options(nomem, nostack, preserves_flags))
    };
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
    unsafe {
        asm!("in eax, dx", out("eax") value, in("dx") port, options(nomem, nostack, preserves_flags))
    };
    value
}

/// Writes `value` to the 32-bit I/O port `port`.
///
/// # Safety
///
/// The write must not break the payload's memory safety, as a device's DMA could.
pub unsafe fn outl(port: u16, value: u32) {
    // SAFETY: the caller guarantees the write is harmless; `out` touches no memory itself.
    unsafe {
        asm!("out dx, eax", in("dx") port, in("eax") value, options(nomem, nostack, preserves_flags))
    };
}

/// Writes `value` to the 16-bit I/O port `port`.
///
/// # Safety
///
/// The write must not break the payload's memory safety, as a device's DMA could.
pub unsafe fn outw(port: u16, value: u16) {
    // SAFETY: the caller guarantees the write is harmless; `out` touches no memory itself.
    unsafe {
        asm!("out dx, ax", in("dx") port, in("ax") value, options(nomem, nostack, preserves_flags))
    };
}

/// Reads the 16-bit I/O port `port`.
///
/// # Safety
///
/// The read must not break the payload's memory safety, as a device's side effects could.
pub unsafe fn inw(port: u16) -> u16 {
    let value: u16;
    // SAFETY: the caller guarantees the read is harmless; `in` touches no memory itself.
    unsafe {
        asm!("in ax, dx", out("ax") value, in("dx") port, options(nomem, nostack, preserves_flags))
    };
    value
}

/// Halts the processor until the next interrupt.
pub fn hlt() {
    // SAFETY: `hlt` only pauses the processor; it touches no memory.
    unsafe { asm!("hlt", options(nomem, nostack)) };
}

/// Halts the processor with interrupts off: only an NMI, an SMI, INIT, or a reset resumes it.
pub fn cli_hlt() {
    // SAFETY: `cli` and `hlt` touch no memory.
    unsafe { asm!("cli", "hlt", options(nomem, nostack)) };
}

/// Halts the processor with interrupts on, until the next interrupt. STI's shadow keeps an
/// interrupt from arriving before the HLT.
pub fn sti_hlt() {
    // SAFETY: `sti` and `hlt` touch no memory; the IDT handles every interrupt that can arrive.
    unsafe { asm!("sti", "hlt", options(nomem, nostack)) };
}

/// Turns interrupts on.
pub fn sti() {
    // SAFETY: `sti` touches no memory; the IDT handles every interrupt that can arrive.
    unsafe { asm!("sti", options(nomem, nostack)) };
}

/// Turns interrupts off.
pub fn cli() {
    // SAFETY: `cli` touches no memory.
    unsafe { asm!("cli", options(nomem, nostack)) };
}

/// CR2: the linear address of the last #PF.
pub fn cr2() -> u64 {
    let value;
    // SAFETY: reading CR2 has no side effects.
    unsafe { asm!("mov {}, cr2", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// CR0.
pub fn cr0() -> u64 {
    let value;
    // SAFETY: reading CR0 has no side effects.
    unsafe { asm!("mov {}, cr0", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// CR4.
pub fn cr4() -> u64 {
    let value;
    // SAFETY: reading CR4 has no side effects.
    unsafe { asm!("mov {}, cr4", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// Writes `value` to CR0.
///
/// # Safety
///
/// The new CR0 must keep the payload running: protected mode and paging stay on.
pub unsafe fn write_cr0(value: u64) {
    // SAFETY: the caller guarantees the new CR0 is harmless.
    unsafe { asm!("mov cr0, {}", in(reg) value, options(nostack, preserves_flags)) };
}

/// Writes back and invalidates the caches.
pub fn wbinvd() {
    // SAFETY: WBINVD keeps memory as it is; it only empties the caches.
    unsafe { asm!("wbinvd", options(nostack, preserves_flags)) };
}

/// CR3: the page tables' physical address.
pub fn cr3() -> u64 {
    let value;
    // SAFETY: reading CR3 has no side effects.
    unsafe { asm!("mov {}, cr3", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// Flushes the TLBs, by reloading CR3. The payload maps no global pages.
pub fn flush_tlb() {
    // SAFETY: reloading CR3 keeps the same page tables.
    unsafe {
        asm!(
            "mov {0}, cr3",
            "mov cr3, {0}",
            out(reg) _,
            options(nostack, preserves_flags)
        )
    };
}

/// The time-stamp counter.
pub fn rdtsc() -> u64 {
    let (low, high): (u32, u32);
    // SAFETY: RDTSC only reads the time-stamp counter.
    unsafe {
        asm!("rdtsc", out("eax") low, out("edx") high, options(nomem, nostack, preserves_flags))
    };
    u64::from(high) << 32 | u64::from(low)
}
