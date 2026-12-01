//! Raw CPUID and MSR dumps, the decoded VMX capabilities, and the CPUID 0xD dynamic-EBX check.

use crate::log;
use crate::report::{self, Item};
use crate::vmx::{self, Bits, Caps, entry, exit, pin, proc, proc2};
use crate::x86;

fn line(cpu: usize, leaf: u32, sub: u32) -> [u32; 4] {
    let r = x86::cpuid(leaf, sub);
    log!(
        "CPUID cpu{cpu} {leaf:08x}.{sub:02x} = {:08x} {:08x} {:08x} {:08x}",
        r[0],
        r[1],
        r[2],
        r[3]
    );
    r
}

pub fn cpuid(cpu: usize) {
    let max = x86::cpuid(0, 0)[0];
    for leaf in 0..=max.min(0x40) {
        match leaf {
            4 => {
                for sub in 0..16 {
                    if line(cpu, 4, sub)[0] & 0x1f == 0 {
                        break;
                    }
                }
            }
            7 => {
                for sub in 0..=x86::cpuid(7, 0)[0].min(8) {
                    line(cpu, 7, sub);
                }
            }
            0xb | 0x1f => {
                for sub in 0..8 {
                    if (line(cpu, leaf, sub)[2] >> 8) & 0xff == 0 {
                        break;
                    }
                }
            }
            0xd => {
                for sub in 0..64 {
                    if sub < 2 || x86::cpuid(0xd, sub) != [0; 4] {
                        line(cpu, 0xd, sub);
                    }
                }
            }
            0x12 => {}
            0xf | 0x10 | 0x14 | 0x17 | 0x18 | 0x1d | 0x1e | 0x20 | 0x23 | 0x24 => {
                line(cpu, leaf, 0);
                line(cpu, leaf, 1);
            }
            _ => {
                line(cpu, leaf, 0);
            }
        }
    }
    let hv = x86::cpuid(0x4000_0000, 0)[0];
    let hv_max = if (0x4000_0000..0x4000_0100).contains(&hv) {
        hv
    } else {
        0x4000_0000
    };
    for leaf in 0x4000_0000..=hv_max {
        line(cpu, leaf, 0);
    }
    let ext = x86::cpuid(0x8000_0000, 0)[0];
    for leaf in 0x8000_0000..=ext.min(0x8000_0030) {
        line(cpu, leaf, 0);
    }
}

pub fn vmx_msrs(cpu: usize) {
    for &(msr, name) in vmx::VMX_MSRS {
        match x86::rdmsr_safe(msr) {
            Some(v) => log!("MSR cpu{cpu} {msr:#010x} {name} = {v:#018x}"),
            None => log!("MSR cpu{cpu} {msr:#010x} {name} = #GP"),
        }
    }
}

const OTHER_MSRS: &[(u32, &str)] = &[
    (0x1b, "IA32_APIC_BASE"),
    (0x48, "IA32_SPEC_CTRL"),
    (0xfe, "IA32_MTRRCAP"),
    (0x10a, "IA32_ARCH_CAPABILITIES"),
    (0x1a0, "IA32_MISC_ENABLE"),
    (0x277, "IA32_PAT"),
    (0x2ff, "IA32_MTRR_DEF_TYPE"),
    (0x345, "IA32_PERF_CAPABILITIES"),
    (0x6e0, "IA32_TSC_DEADLINE"),
    (0xda0, "IA32_XSS"),
    (0xc000_0080, "IA32_EFER"),
    (0x4000_0000, "HV_X64_MSR_GUEST_OS_ID"),
    (0x4000_0001, "HV_X64_MSR_HYPERCALL"),
    (0x4000_0002, "HV_X64_MSR_VP_INDEX"),
    (0x4000_0022, "HV_X64_MSR_TSC_FREQUENCY"),
    (0x4000_0023, "HV_X64_MSR_APIC_FREQUENCY"),
];

pub fn other_msrs(cpu: usize) {
    for &(msr, name) in OTHER_MSRS {
        match x86::rdmsr_safe(msr) {
            Some(v) => log!("MSR cpu{cpu} {msr:#010x} {name} = {v:#018x}"),
            None => log!("MSR cpu{cpu} {msr:#010x} {name} = #GP"),
        }
    }
}

fn ctl(name: &str, msr: u64, names: &'static [(u32, &'static str)]) {
    log!("VMX {name} must-be-1: {}", Bits(msr & 0xffff_ffff, names));
    log!("VMX {name} may-be-1:  {}", Bits(msr >> 32, names));
}

pub fn decode(caps: &Caps) {
    let b = caps.basic;
    log!(
        "VMX basic: revision={:#x} vmcs-size={} memtype={} ins-outs-info={} true-ctls={} no-err-code-check={}",
        caps.revision(),
        (b >> 32) & 0x1fff,
        (b >> 50) & 0xf,
        (b >> 54) & 1,
        (b >> 55) & 1,
        (b >> 56) & 1
    );
    ctl("pin", caps.pin, pin::NAMES);
    ctl("proc", caps.proc, proc::NAMES);
    ctl("proc2", caps.proc2, proc2::NAMES);
    ctl("exit", caps.exit, exit::NAMES);
    ctl("entry", caps.entry, entry::NAMES);
    let m = caps.misc;
    log!(
        "VMX misc: preempt-rate={} lma-store={} hlt={} shutdown={} wait-for-sipi={} pt={} cr3-targets={} msr-list={} vmwrite-any={} inject-len0={}",
        m & 0x1f,
        (m >> 5) & 1,
        (m >> 6) & 1,
        (m >> 7) & 1,
        (m >> 8) & 1,
        (m >> 14) & 1,
        (m >> 16) & 0x1ff,
        512 * (((m >> 25) & 7) + 1),
        (m >> 29) & 1,
        (m >> 30) & 1
    );
    log!("VMX ept/vpid: {}", Bits(caps.ept_vpid, vmx::EPT_VPID_NAMES));
    log!(
        "VMX cr0 fixed0={:#x} fixed1={:#x} cr4 fixed0={:#x} fixed1={:#x}",
        caps.cr0_fixed0,
        caps.cr0_fixed1,
        caps.cr4_fixed0,
        caps.cr4_fixed1
    );
}

/// CPUID(0xD, 0).EBX must follow XCR0 (QEMU 11.1 under WHPX reports a static value).
pub fn xsave_ebx(cpu: usize) {
    if x86::cpuid(1, 0)[2] & (1 << 26) == 0 {
        return report::skip(cpu, Item::XsaveEbx, format_args!("no XSAVE"));
    }
    let cr4 = x86::cr4();
    // SAFETY: enabling OSXSAVE and switching XCR0 between supported user states is reversible and
    // the firmware does not touch extended state while the probe runs.
    let (xcr0, x87_sse, avx) = unsafe {
        x86::write_cr4(cr4 | x86::CR4_OSXSAVE);
        let xcr0 = x86::xgetbv(0);
        x86::xsetbv(0, 0x3);
        let a = x86::cpuid(0xd, 0)[1];
        let supported = u64::from(x86::cpuid(0xd, 0)[0]);
        let b = if supported & 4 != 0 {
            x86::xsetbv(0, 0x7);
            Some(x86::cpuid(0xd, 0)[1])
        } else {
            None
        };
        x86::xsetbv(0, xcr0);
        x86::write_cr4(cr4);
        (xcr0, a, b)
    };
    let max = x86::cpuid(0xd, 0)[2];
    match avx {
        Some(avx) => report::check(
            cpu,
            Item::XsaveEbx,
            avx > x87_sse,
            format_args!(
                "EBX={x87_sse} with XCR0=0x3, {avx} with XCR0=0x7 (firmware XCR0={xcr0:#x}); ECX(max)={max}"
            ),
        ),
        None => report::skip(
            cpu,
            Item::XsaveEbx,
            format_args!("no AVX state; EBX={x87_sse} ECX={max}"),
        ),
    }
}
