// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The instructions and MSRs that the probe uses outside SVM. The probe runs alone on one CPU,
//! which it owns, so these are safe to call.

use core::arch::asm;

pub const EFER: u32 = 0xc000_0080;
pub const VM_CR: u32 = 0xc001_0114;
pub const VM_HSAVE_PA: u32 = 0xc001_0117;
/// EFER.SVME.
pub const SVME: u64 = 1 << 12;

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

pub fn cli() {
    // SAFETY: masking interrupts has no memory effects.
    unsafe { asm!("cli", options(nomem, nostack)) };
}
