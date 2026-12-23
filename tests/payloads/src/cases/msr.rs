// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! MSRs. The root reads and writes most MSRs directly, while hv hides VMX and its MSRs, owns the
//! feature-control MSR, refuses to relocate the APIC, and presents the root's x2APIC as locked
//! (docs/PLAN.md section 4.3). On AMD's processors, hv follows AMD's MSR table instead
//! (docs/architecture/root-partition.md, "Intercepts"), which has neither IA32_MISC_ENABLE nor
//! IA32_BIOS_UPDT_TRIG, Intel's, and lets the root set IA32_DEBUGCTL's BTF alone.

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
const IA32_BIOS_UPDT_TRIG: u32 = 0x79;
/// AMD's microcode loader, whose writes hv drops, as it drops IA32_BIOS_UPDT_TRIG's on Intel's.
const PATCH_LOADER: u32 = 0xc001_0020;
const IA32_CORE_CAPABILITIES: u32 = 0xcf;
const IA32_MISC_ENABLE: u32 = 0x1a0;
const IA32_DEBUGCTL: u32 = 0x1d9;
const IA32_XSS: u32 = 0xda0;
/// IA32_ARCH_CAPABILITIES's bits that hv clears: 9 to 11, 16, 22, 23, 32, and 63, for MSRs that it
/// denies the root.
const ARCH_HIDDEN: u64 =
    1 << 9 | 1 << 10 | 1 << 11 | 1 << 16 | 1 << 22 | 1 << 23 | 1 << 32 | 1 << 63;
/// CPUID.(EAX=7,ECX=0):EDX: IA32_CORE_CAPABILITIES exists; and its bits 0 to 2 and 6, which hv
/// clears.
const CORE_CAPABILITIES: u32 = 1 << 30;
const CORE_HIDDEN: u64 = 1 << 0 | 1 << 1 | 1 << 2 | 1 << 6;
/// The IA32_MISC_ENABLE bits that the root can't flip under hv.
const MISC_LOCKED: [(u64, &str); 3] = [
    (
        1 << 18,
        "flipping IA32_MISC_ENABLE's MONITOR enable (bit 18) raises #GP",
    ),
    (
        1 << 22,
        "flipping IA32_MISC_ENABLE's CPUID limit (bit 22) raises #GP",
    ),
    (
        1 << 34,
        "flipping IA32_MISC_ENABLE's XD disable (bit 34) raises #GP",
    ),
];
/// IA32_DEBUGCTL's LBR and BTF, which hv lets the root set, TR, which it doesn't, and the freezes
/// of the LBRs on a PMI and of the counters in SMM, which it lets the root set where every CPU
/// takes them. On AMD's processors, it lets the root set BTF alone, since it doesn't virtualize the
/// LBR records there.
const DEBUGCTL_LBR: u64 = 1 << 0;
const DEBUGCTL_BTF: u64 = 1 << 1;
const DEBUGCTL_TR: u64 = 1 << 6;
const DEBUGCTL_FREEZE_LBRS_ON_PMI: u64 = 1 << 11;
const DEBUGCTL_FREEZE_WHILE_SMM: u64 = 1 << 14;
/// CPUID leaf 0Ah, the PMU's, whose EAX has its version in bits 7:0; CPUID.01H:ECX's bit for
/// IA32_PERF_CAPABILITIES; and that MSR's bit for the freeze in SMM.
const LEAF_PMU: u32 = 0xa;
const PDCM: u32 = 1 << 15;
const IA32_PERF_CAPABILITIES: u32 = 0x345;
const PERF_FREEZE_WHILE_SMM: u64 = 1 << 12;
/// CPUID leaf 0Dh, whose subleaf 1 lists XSAVES in EAX and IA32_XSS's components in ECX and EDX;
/// and Intel PT's component, which hv hides.
const LEAF_XSAVE: u32 = 0xd;
const XSAVES: u32 = 1 << 3;
const XSS_PT: u64 = 1 << 8;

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
    view(h);
}

/// The MSRs whose view hv shapes beyond plain access (`root-vmx`): capabilities that it hides,
/// controls that it keeps, and writes that it drops or refuses.
fn view(h: &mut Harness) {
    h.check_under_hv(
        "IA32_ARCH_CAPABILITIES has bits 9, 10, 11, 16, 22, 23, 32, and 63 clear",
        || catch::rdmsr(IA32_ARCH_CAPABILITIES).is_ok_and(|caps| caps & ARCH_HIDDEN == 0),
    );
    h.check_under_hv(
        "IA32_CORE_CAPABILITIES has bits 0, 1, 2, and 6 clear, or raises #GP without its CPUID bit",
        || {
            let core = x86::cpuid(7, 0).edx & CORE_CAPABILITIES != 0;
            match catch::rdmsr(IA32_CORE_CAPABILITIES) {
                Ok(caps) => core && caps & CORE_HIDDEN == 0,
                Err(exception) => !core && exception.vector == GP,
            }
        },
    );
    h.check_under_hv("writing IA32_CORE_CAPABILITIES raises #GP", || {
        raises_gp(IA32_CORE_CAPABILITIES, |caps| caps)
    });
    let amd = amd();
    if amd {
        h.check_under_hv(
            "reading IA32_MISC_ENABLE raises #GP: AMD's processors have none",
            || catch::rdmsr(IA32_MISC_ENABLE).is_err_and(|exception| exception.vector == GP),
        );
    } else {
        for (bit, what) in MISC_LOCKED {
            h.check_under_hv(what, || raises_gp(IA32_MISC_ENABLE, |misc| misc ^ bit));
        }
        h.check_under_hv("IA32_MISC_ENABLE keeps its own value", || {
            keeps(IA32_MISC_ENABLE, |misc| misc)
        });
    }
    let (bits, what) = if amd {
        (DEBUGCTL_BTF, "IA32_DEBUGCTL takes BTF")
    } else {
        (
            DEBUGCTL_LBR | DEBUGCTL_BTF,
            "IA32_DEBUGCTL takes LBR and BTF",
        )
    };
    h.check_under_hv(what, || {
        let Ok(debugctl) = catch::rdmsr(IA32_DEBUGCTL) else {
            return false;
        };
        // SAFETY: LBR only records branches, and BTF matters only with RFLAGS.TF, which the
        // payload never sets. The MSR gets its value back.
        let taken = unsafe { catch::wrmsr(IA32_DEBUGCTL, debugctl | bits) }.is_ok();
        // SAFETY: as above.
        unsafe { restore(IA32_DEBUGCTL, debugctl) };
        taken
    });
    if amd {
        h.check_under_hv("setting IA32_DEBUGCTL's LBR raises #GP", || {
            raises_gp(IA32_DEBUGCTL, |debugctl| debugctl | DEBUGCTL_LBR)
        });
    }
    h.check_under_hv("setting IA32_DEBUGCTL's TR raises #GP", || {
        raises_gp(IA32_DEBUGCTL, |debugctl| debugctl | DEBUGCTL_TR)
    });
    for (bit, listed, what) in freezes() {
        let set = |debugctl| debugctl | bit;
        if listed && !amd {
            h.check_under_hv(
                format_args!("IA32_DEBUGCTL's {what}, which the PMU lists, holds or raises #GP"),
                || keeps(IA32_DEBUGCTL, set) || raises_gp(IA32_DEBUGCTL, set),
            );
        } else {
            h.check_under_hv(
                format_args!("setting IA32_DEBUGCTL's {what}, which hv can't offer, raises #GP"),
                || raises_gp(IA32_DEBUGCTL, set),
            );
        }
    }
    let (loader, what) = if amd {
        (PATCH_LOADER, "a write to PATCH_LOADER doesn't fault")
    } else {
        (
            IA32_BIOS_UPDT_TRIG,
            "a write to IA32_BIOS_UPDT_TRIG doesn't fault",
        )
    };
    h.check_under_hv(what, || {
        // SAFETY: under hv, which drops the write, a microcode load does nothing.
        unsafe { catch::wrmsr(loader, 0) }.is_ok()
    });
    if amd {
        h.check_under_hv(
            "a write to IA32_BIOS_UPDT_TRIG raises #GP: AMD's processors have none",
            || raises_gp(IA32_BIOS_UPDT_TRIG, |_| 0),
        );
    }
    h.check_under_hv(
        "IA32_XSS refuses the components that CPUID doesn't list",
        || {
            let xsave = x86::cpuid(LEAF_XSAVE, 1);
            let listed = u64::from(xsave.ecx) | u64::from(xsave.edx) << 32;
            if xsave.eax & XSAVES == 0 {
                raises_gp(IA32_XSS, |xss| xss)
            } else {
                listed & XSS_PT != 0 || raises_gp(IA32_XSS, |xss| xss | XSS_PT)
            }
        },
    );
}

/// Whether hv follows AMD's MSR table: on AMD's and Hygon's processors, where it runs the root
/// under SVM, and where hypercalls execute VMMCALL.
fn amd() -> bool {
    x86::vmmcall()
}

/// IA32_DEBUGCTL's freezes, each with whether the CPU's PMU lists it (SDM Vol. 3B §20.4.1, §20.4.7)
/// and its name.
fn freezes() -> [(u64, bool, &'static str); 2] {
    let version = x86::cpuid(LEAF_PMU, 0).eax & 0xff;
    let in_smm = x86::cpuid(1, 0).ecx & PDCM != 0
        && catch::rdmsr(IA32_PERF_CAPABILITIES).is_ok_and(|caps| caps & PERF_FREEZE_WHILE_SMM != 0);
    [
        (
            DEBUGCTL_FREEZE_LBRS_ON_PMI,
            version >= 2,
            "freeze of the LBRs on a PMI",
        ),
        (
            DEBUGCTL_FREEZE_WHILE_SMM,
            in_smm,
            "freeze of the counters in SMM",
        ),
    ]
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
/// because a disabled APIC can't enter x2APIC mode directly (SDM Vol. 3A, section 13.12.5).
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
