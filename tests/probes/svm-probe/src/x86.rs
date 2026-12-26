// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The instructions, MSRs, and local APIC registers that the probe uses outside SVM. The probe runs
//! alone on one CPU, which it owns, so these are safe to call.

use core::arch::asm;

pub const EFER: u32 = 0xc000_0080;
pub const LSTAR: u32 = 0xc000_0082;
pub const KERNEL_GS_BASE: u32 = 0xc000_0102;
pub const VM_CR: u32 = 0xc001_0114;
pub const VM_HSAVE_PA: u32 = 0xc001_0117;
/// EFER.SVME.
pub const SVME: u64 = 1 << 12;
/// EFER.LME and EFER.LMA.
pub const LME: u64 = 1 << 8;
pub const LMA: u64 = 1 << 10;
/// CR0.PG, CR4.PSE, and CR4.PAE.
pub const PG: u64 = 1 << 31;
pub const PSE: u64 = 1 << 4;
pub const PAE: u64 = 1 << 5;
/// The local APIC's MMIO page, where QEMU leaves it.
const LAPIC: u64 = 0xfee0_0000;

pub fn cpuid(leaf: u32, subleaf: u32) -> [u32; 4] {
    let (eax, ebx, ecx, edx): (u32, u64, u32, u32);
    // SAFETY: CPUID only reports the processor's features. LLVM reserves RBX, which this saves and
    // restores around it.
    unsafe {
        asm!("mov {b}, rbx", "cpuid", "xchg {b}, rbx", b = out(reg) ebx,
            inout("eax") leaf => eax, inout("ecx") subleaf => ecx, out("edx") edx,
            options(nomem, nostack, preserves_flags));
    }
    [eax, ebx as u32, ecx, edx]
}

pub fn rdmsr(msr: u32) -> u64 {
    let (low, high): (u32, u32);
    // SAFETY: the probe reads only MSRs that its CPU implements.
    unsafe {
        asm!("rdmsr", in("ecx") msr, out("eax") low, out("edx") high, options(nomem, nostack))
    };
    u64::from(high) << 32 | u64::from(low)
}

pub fn wrmsr(msr: u32, value: u64) {
    // SAFETY: the probe writes only MSRs that its CPU implements, with values it checked; it owns
    // the CPU, so nothing else depends on them.
    unsafe {
        asm!("wrmsr", in("ecx") msr, in("eax") value as u32, in("edx") (value >> 32) as u32,
            options(nostack));
    }
}

pub fn rdtsc() -> u64 {
    let (low, high): (u32, u32);
    // SAFETY: RDTSC only reads the time-stamp counter.
    unsafe { asm!("rdtsc", out("eax") low, out("edx") high, options(nomem, nostack)) };
    u64::from(high) << 32 | u64::from(low)
}

/// CR0, CR3, and CR4.
pub fn crs() -> [u64; 3] {
    let (cr0, cr3, cr4): (u64, u64, u64);
    // SAFETY: reading the control registers has no side effects.
    unsafe {
        asm!("mov {}, cr0", "mov {}, cr3", "mov {}, cr4", out(reg) cr0, out(reg) cr3, out(reg) cr4,
            options(nomem, nostack, preserves_flags));
    }
    [cr0, cr3, cr4]
}

/// The GDTR's limit and base.
pub fn gdtr() -> (u16, u64) {
    let mut pointer = [0u8; 10];
    // SAFETY: SGDT stores 10 bytes, which `pointer` holds.
    unsafe { asm!("sgdt [{}]", in(reg) pointer.as_mut_ptr(), options(nostack, preserves_flags)) };
    let [l0, l1, base @ ..] = pointer;
    (u16::from_le_bytes([l0, l1]), u64::from_le_bytes(base))
}

pub fn sti() {
    // SAFETY: L1's IDT handles every vector that the probe raises (`idt`).
    unsafe { asm!("sti", options(nomem, nostack)) };
}

pub fn cli() {
    // SAFETY: masking interrupts has no memory effects.
    unsafe { asm!("cli", options(nomem, nostack)) };
}

/// Busy-waits for about `n` iterations, which gives a pending interrupt time to arrive.
pub fn spin(n: u32) {
    for _ in 0..n {
        core::hint::spin_loop();
    }
}

/// Masks the 8259 PICs, whose IRQ 0 the firmware routes to vector 8, maps the local APIC's 2 MiB
/// page, uncached, into the PVH entry's page tables, which map only the first GiB, and enables the
/// APIC with spurious vector 0xff and LINT0 masked.
pub fn lapic_init() {
    #[repr(C, align(4096))]
    struct Table([u64; 512]);
    static mut PD: Table = Table([0; 512]);
    // SAFETY: masking every IRQ at both PICs only holds legacy interrupts back.
    unsafe { asm!("out 0x21, al", "out 0xa1, al", in("al") 0xffu8, options(nomem, nostack)) };
    let pd = (&raw mut PD).cast::<u64>();
    // SAFETY: the page tables identity-map the first GiB, where they and `PD` lie: PML4 entry 0 points
    // at the PDPT, whose entry 3 (3 GiB to 4 GiB) is free.
    unsafe {
        pd.add(((LAPIC >> 21) & 511) as usize).write(LAPIC | 0x9b); // present, writable, PWT, PCD, 2 MiB
        let pml4 = (crs()[1] & !0xfff) as *const u64;
        let pdpt = (pml4.read() & !0xfff) as *mut u64;
        pdpt.add(3).write(pd as u64 | 0x03);
        asm!("mov {0}, cr3", "mov cr3, {0}", out(reg) _, options(nostack));
    }
    lapic_write(0xf0, 0x1ff);
    lapic_write(0x350, 1 << 16);
}

pub fn lapic_write(register: u64, value: u32) {
    // SAFETY: `lapic_init` mapped the APIC's registers, and `register` is one of them.
    unsafe { ((LAPIC + register) as *mut u32).write_volatile(value) };
}

/// Sends this CPU a fixed IPI with `vector`.
pub fn self_ipi(vector: u8) {
    lapic_write(0x310, 0);
    lapic_write(0x300, 1 << 18 | u32::from(vector)); // destination shorthand: self
}
