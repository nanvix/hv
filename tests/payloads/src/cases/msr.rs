// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! MSRs. The root reads and writes most MSRs directly, while hv hides VMX and its MSRs, owns the
//! feature-control MSR, refuses to relocate the APIC, and presents the root's x2APIC as locked
//! (docs/PLAN.md section 4.3).

use crate::catch::{self, GP};
use crate::harness::Harness;
use crate::x86;

const IA32_APIC_BASE: u32 = 0x1b;
const IA32_FEATURE_CONTROL: u32 = 0x3a;
const IA32_XAPIC_DISABLE_STATUS: u32 = 0xbd;
const IA32_ARCH_CAPABILITIES: u32 = 0x10a;
const IA32_PAT: u32 = 0x277;
const IA32_VMX_BASIC: u32 = 0x480;
const IA32_EFER: u32 = 0xc000_0080;
const IA32_LSTAR: u32 = 0xc000_0082;
const IA32_KERNEL_GS_BASE: u32 = 0xc000_0102;
/// An MSR that no processor has, outside the ranges that VMX's MSR bitmaps cover.
const MISSING: u32 = 0x1234_5678;

/// IA32_APIC_BASE's BSP flag, x2APIC mode, global enable, and base address.
const APIC_BSP: u64 = 1 << 8;
const APIC_EXTD: u64 = 1 << 10;
const APIC_EN: u64 = 1 << 11;
const APIC_ADDRESS: u64 = 0x000f_ffff_ffff_f000;
/// An APIC base address other than the default one.
const ELSEWHERE: u64 = 0xfed0_0000;
/// IA32_EFER's LME and LMA.
const LONG_MODE: u64 = 1 << 8 | 1 << 10;
/// CPUID.(EAX=7,ECX=0):EDX: IA32_ARCH_CAPABILITIES exists.
const ARCH_CAPABILITIES: u32 = 1 << 29;
/// IA32_ARCH_CAPABILITIES's XAPIC_DISABLE_STATUS: IA32_XAPIC_DISABLE_STATUS exists.
const XAPIC_DISABLE_STATUS: u64 = 1 << 21;
/// IA32_XAPIC_DISABLE_STATUS's LEGACY_XAPIC_DISABLED: the x2APIC can't be left.
const LEGACY_XAPIC_DISABLED: u64 = 1 << 0;
/// The PAT's memory types UC and UC-.
const UC: u64 = 0x00;
const UC_MINUS: u64 = 0x07;
/// A canonical address for the address MSRs.
const CANONICAL: u64 = 0xffff_8000_1234_5000;
/// How many reads may see the same TSC.
const TSC_TRIES: u32 = 1_000_000;

pub fn run(h: &mut Harness) {
    let first = x86::rdtsc();
    h.check(
        "the TSC counts up",
        (0..TSC_TRIES).any(|_| x86::rdtsc() > first),
    );
    let efer = catch::rdmsr(IA32_EFER);
    h.check(
        "IA32_EFER has long mode on",
        efer.is_ok_and(|efer| efer & LONG_MODE == LONG_MODE),
    );
    let apic = catch::rdmsr(IA32_APIC_BASE);
    let bsp = h.bsp();
    h.check(
        "IA32_APIC_BASE has the BSP flag on the BSP only",
        apic.is_ok_and(|apic| (apic & APIC_BSP != 0) == bsp),
    );
    h.check("IA32_PAT keeps a value", keeps(IA32_PAT, other_pat));
    h.check("IA32_LSTAR keeps a value", keeps(IA32_LSTAR, |_| CANONICAL));
    h.check(
        "IA32_KERNEL_GS_BASE keeps a value",
        keeps(IA32_KERNEL_GS_BASE, |_| CANONICAL),
    );
    h.check_under_hv("reading a missing MSR raises #GP", || {
        catch::rdmsr(MISSING).is_err_and(|exception| exception.vector == GP)
    });
    h.check_under_hv("writing a missing MSR raises #GP", || {
        raises_gp(MISSING, |_| 0)
    });
    h.check_under_hv("IA32_VMX_BASIC raises #GP", || {
        catch::rdmsr(IA32_VMX_BASIC).is_err_and(|exception| exception.vector == GP)
    });
    h.check_under_hv("writing IA32_FEATURE_CONTROL raises #GP", || {
        raises_gp(IA32_FEATURE_CONTROL, |control| control)
    });
    h.check_under_hv("relocating the APIC raises #GP", || {
        raises_gp(IA32_APIC_BASE, |apic| apic & !APIC_ADDRESS | ELSEWHERE)
    });
    h.check_under_hv("the x2APIC is locked", locked);
    // The payload runs in x2APIC mode, and x2APIC mode can't go to xAPIC mode directly.
    h.check(
        "leaving x2APIC mode raises #GP",
        raises_gp(IA32_APIC_BASE, |apic| apic & !APIC_EXTD),
    );
    h.check_under_hv("disabling the x2APIC raises #GP", || {
        raises_gp(IA32_APIC_BASE, |apic| apic & !(APIC_EN | APIC_EXTD))
    });
}

/// The PAT with its last entry switched between UC and UC-. No mapping uses it: the boot page
/// tables all select entry 0.
fn other_pat(pat: u64) -> u64 {
    let last = if pat >> 56 == UC { UC_MINUS } else { UC };
    pat & !(0xff << 56) | last << 56
}

/// Whether the MSR `msr` reads back `change(value)` once written with it, and `value` once
/// restored.
fn keeps(msr: u32, change: impl FnOnce(u64) -> u64) -> bool {
    let Ok(value) = catch::rdmsr(msr) else {
        return false;
    };
    let changed = change(value);
    // SAFETY: the callers' changes reach MSRs that the payload doesn't use, and get undone.
    let kept = unsafe { catch::wrmsr(msr, changed) }.is_ok() && catch::rdmsr(msr) == Ok(changed);
    // SAFETY: the MSR gets back the value it had.
    unsafe { restore(msr, value) };
    kept && catch::rdmsr(msr) == Ok(value)
}

/// Whether writing `change(value)` to the MSR `msr` raises #GP. A write that doesn't is undone.
fn raises_gp(msr: u32, change: impl Fn(u64) -> u64) -> bool {
    let value = catch::rdmsr(msr).unwrap_or_default();
    // SAFETY: the write should fault, and gets undone if it doesn't.
    match unsafe { catch::wrmsr(msr, change(value)) } {
        Err(exception) => exception.vector == GP,
        Ok(()) => {
            // SAFETY: the MSR gets back the value it had.
            unsafe { restore(msr, value) };
            false
        }
    }
}

/// Writes `value` back to the MSR `msr`. An APIC base in x2APIC mode goes through xAPIC mode,
/// because a disabled APIC can't enter x2APIC mode directly (SDM Vol. 3A, section 12.12.5).
///
/// # Safety
///
/// `value` is the value that the MSR had.
unsafe fn restore(msr: u32, value: u64) {
    if msr == IA32_APIC_BASE && value & APIC_EXTD != 0 {
        // SAFETY: enabling the xAPIC from any state but x2APIC mode, which refuses it.
        let _ = unsafe { catch::wrmsr(msr, value & !APIC_EXTD) };
    }
    // SAFETY: the caller guarantees `value` is the MSR's own.
    let _ = unsafe { catch::wrmsr(msr, value) };
}

/// Whether the x2APIC is locked: IA32_ARCH_CAPABILITIES lists IA32_XAPIC_DISABLE_STATUS, which
/// says the xAPIC is disabled.
fn locked() -> bool {
    x86::cpuid(7, 0).edx & ARCH_CAPABILITIES != 0
        && catch::rdmsr(IA32_ARCH_CAPABILITIES).is_ok_and(|caps| caps & XAPIC_DISABLE_STATUS != 0)
        && catch::rdmsr(IA32_XAPIC_DISABLE_STATUS)
            .is_ok_and(|status| status & LEGACY_XAPIC_DISABLED != 0)
}
