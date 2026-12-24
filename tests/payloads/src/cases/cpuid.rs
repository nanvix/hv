// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! CPUID. Under hv, the root sees the processor's CPUID minus the features that hv keeps for itself
//! or doesn't virtualize, VMX and the hypervisor bit among them, plus hv's discovery leaves
//! (docs/PLAN.md sections 4.3 and 4.8, and `root-vmx`'s CPUID view), whose features leaf reports
//! stage B, hv's own local APICs for children, their timers' frequency, and the registers of the
//! events that hv holds for a stage A VP and of a stage B VP's latched INIT and SIPI. hv shows the
//! x2APIC, which it switches the root's APICs to, and IA32_ARCH_CAPABILITIES, which presents that
//! x2APIC as locked. When hv runs nested under a hypervisor that forces MWAIT and MONITOR exits, as
//! WHPX's does, it hides MONITOR and MWAIT too (`nested`); under KVM's nesting, which forces
//! neither, it leaves their leaf to the root (`nested=kvm`). It hides RDSEED on the AMD models that
//! may return a number that isn't random. The limits leaf reports the partition cap that hv.toml
//! sets, which the command line repeats (`partitions=`).

use hv_abi::boot::DEFAULT_PARTITIONS;
use hv_abi::discovery::{Features, LEAF_FEATURES, LEAF_LIMITS};

use crate::cmdline::{self, Env};
use crate::harness::Harness;
use crate::x86;

/// The features that hv shows, as [`HIDDEN`] lists them. Linux reads IA32_ARCH_CAPABILITIES, whose
/// bits the msr case checks, only when CPUID enumerates it.
#[rustfmt::skip]
const SHOWN: &[(u32, u32, Reg, u32, &str)] = &[
    (1, 0, Reg::Ecx, 1 << 21, "the x2APIC is shown"),
    (7, 0, Reg::Edx, 1 << 29, "IA32_ARCH_CAPABILITIES is shown"),
];
/// CPUID.(EAX=7,ECX=0):EBX's RDSEED.
const RDSEED: u32 = 1 << 18;
/// CPUID.1:ECX's MONITOR, for MONITOR and MWAIT, CPUID.(EAX=7,ECX=1):EDX's MWAIT, for MWAIT even
/// without it, and their leaf.
const MONITOR: u32 = 1 << 3;
const MWAIT: u32 = 1 << 23;
const LEAF_MONITOR: u32 = 5;

/// The features that hv hides: their CPUID leaves and subleaves, their bits in EAX, EBX, ECX, or
/// EDX, and their checks.
#[rustfmt::skip]
const HIDDEN: &[(u32, u32, Reg, u32, &str)] = &[
    (1, 0, Reg::Ecx, 1 << 31, "the hypervisor bit is hidden"),
    (1, 0, Reg::Ecx, 1 << 5, "VMX is hidden"),
    (1, 0, Reg::Ecx, 1 << 6, "SMX is hidden"),
    (1, 0, Reg::Ecx, 1 << 2, "DTES64 is hidden"),
    (1, 0, Reg::Ecx, 1 << 4, "DS_CPL is hidden"),
    (1, 0, Reg::Ecx, 1 << 11, "SDBG is hidden"),
    (1, 0, Reg::Ecx, 1 << 18, "DCA is hidden"),
    (1, 0, Reg::Edx, 1 << 21, "DS is hidden"),
    (6, 0, Reg::Eax, 1 << 13 | 1 << 18 | 1 << 19 | 1 << 23 | 1 << 25, "HDC, fast HWP, HFI, and ITD are hidden"),
    (6, 0, Reg::Ecx, 0xff << 8, "leaf 6's ECX[15:8], for Thread Director, is 0"),
    (6, 0, Reg::Edx, u32::MAX, "leaf 6's EDX, for HFI and Thread Director, is 0"),
    (7, 0, Reg::Ebx, 1 << 2, "SGX is hidden"),
    (7, 0, Reg::Ebx, 1 << 12 | 1 << 15, "RDT is hidden"),
    (7, 0, Reg::Ebx, 1 << 14, "MPX is hidden"),
    (7, 0, Reg::Ebx, 1 << 25, "Intel PT is hidden"),
    (7, 0, Reg::Ecx, 1 << 24, "bus-lock detection is hidden"),
    (7, 0, Reg::Ecx, 1 << 29, "ENQCMD is hidden"),
    (7, 0, Reg::Ecx, 1 << 30, "SGX launch control is hidden"),
    (7, 0, Reg::Edx, 1 << 5, "UINTR is hidden"),
    (7, 0, Reg::Edx, 1 << 13, "TSX force-abort is hidden"),
    (7, 0, Reg::Edx, 1 << 18, "PCONFIG is hidden"),
    (7, 0, Reg::Edx, 1 << 19, "arch LBR is hidden"),
    (7, 1, Reg::Eax, 1 << 17, "FRED is hidden"),
    (7, 1, Reg::Eax, 1 << 22, "HRESET is hidden"),
    (7, 1, Reg::Eax, 1 << 27, "MSRLIST is hidden"),
    (7, 1, Reg::Ebx, 1 << 0, "PPIN is hidden"),
    (7, 1, Reg::Ecx, 1 << 5, "MSR_IMM is hidden"),
    (7, 1, Reg::Edx, 1 << 21, "APX is hidden"),
    (0x19, 0, Reg::Ebx, 1 << 4, "Key Locker's IWKey backup is hidden"),
];
/// The leaves of hidden features, which read zeros under hv.
const EMPTY: &[(u32, &str)] = &[
    (0x9, "leaf 0x9, DCA's, reads zeros"),
    (0xf, "leaf 0xf, RDT monitoring's, reads zeros"),
    (0x10, "leaf 0x10, RDT allocation's, reads zeros"),
    (0x12, "leaf 0x12, SGX's, reads zeros"),
    (0x14, "leaf 0x14, Intel PT's, reads zeros"),
    (0x1b, "leaf 0x1b, PCONFIG's, reads zeros"),
    (0x1c, "leaf 0x1c, arch LBR's, reads zeros"),
    (0x20, "leaf 0x20, HRESET's, reads zeros"),
];
/// The XSAVE leaf, and the state components that hv lets the root see: XCR0's in its subleaf 0's
/// EAX, and IA32_XSS's (CET_U, CET_S, and HWP) in its subleaf 1's ECX.
const LEAF_XSAVE: u32 = 0xd;
const XCR0_COMPONENTS: u32 = 0x6_02e7;
const XSS_COMPONENTS: u32 = 0x1_1800;
/// hv's vendor leaf, the first of its discovery leaves (hv-abi's `discovery` module).
const LEAF_VENDOR: u32 = 0x4000_0000;
/// hv's frequency leaf, whose EAX and EBX hold the TSC's frequency in Hz.
const LEAF_FREQUENCY: u32 = 0x4000_0005;
/// hv's fast-path leaf, its highest discovery leaf once it has a fast path, and the bits in the
/// leaf's EAX of the fast paths that hv has: the hypercall page's, the remote flush's, the VP
/// index's, reference time's where the TSC runs faster than 10 MHz, and the MTRRs' (hv-abi's
/// `discovery::FastPaths`).
const LEAF_FAST_PATHS: u32 = 0x4000_0006;
const HYPERCALL_PAGE: u32 = 1 << 0;
const REMOTE_FLUSH: u32 = 1 << 1;
const VP_INDEX: u32 = 1 << 3;
const REFERENCE_TIME: u32 = 1 << 4;
const MTRRS: u32 = 1 << 5;
/// The vendor leaf's EBX, ECX, and EDX: "Nanvix hv", padded with NULs.
const SIGNATURE: [u32; 3] = [
    u32::from_le_bytes(*b"Nanv"),
    u32::from_le_bytes(*b"ix h"),
    u32::from_le_bytes(*b"v\0\0\0"),
];

/// A CPUID register, as an index into EAX, EBX, ECX, and EDX.
#[derive(Clone, Copy)]
enum Reg {
    Eax,
    Ebx,
    Ecx,
    Edx,
}

pub fn run(h: &mut Harness) {
    // A leaf past the highest basic one reads as the highest one, so it counts as zeros here.
    let max = x86::cpuid(0, 0).eax;
    let read = |leaf: u32, subleaf: u32| {
        let values = x86::cpuid(leaf, subleaf);
        let values = [values.eax, values.ebx, values.ecx, values.edx];
        if leaf <= max { values } else { [0; 4] }
    };
    for &(leaf, subleaf, reg, bits, what) in HIDDEN {
        let value = read(leaf, subleaf)[reg as usize];
        h.check_under_hv(what, || value & bits == 0);
    }
    for &(leaf, subleaf, reg, bits, what) in SHOWN {
        let value = read(leaf, subleaf)[reg as usize];
        h.check_under_hv(what, || value & bits == bits);
    }
    let rdseed = "RDSEED is hidden, since it may return a number that isn't random";
    if rdseed_broken() {
        h.check_under_hv(rdseed, || read(7, 0)[Reg::Ebx as usize] & RDSEED == 0);
    } else {
        h.skip(rdseed, "only on AMD's Zen 5 and on Zen 2's model 47h");
    }
    let monitor = "MONITOR and MWAIT are hidden, and their leaf reads zeros";
    let hidden = read(1, 0)[Reg::Ecx as usize] & MONITOR == 0
        && read(7, 1)[Reg::Edx as usize] & MWAIT == 0
        && read(LEAF_MONITOR, 0) == [0; 4];
    let cmdline = h.boot().cmdline;
    let kvm = cmdline::value(cmdline, b"nested").is_some_and(|value| value == b"kvm");
    match (h.env(), cmdline::has(cmdline, b"nested"), kvm) {
        (Env::Hv, true, _) => h.check(monitor, hidden),
        // QEMU's leaf 5 isn't zeros, whatever leaf 1 says of MONITOR.
        (Env::Hv, false, true) => h.check(
            "MONITOR's leaf passes through, since nothing forces MWAIT or MONITOR exits",
            read(LEAF_MONITOR, 0) != [0; 4],
        ),
        (Env::Hv, false, false) => h.skip(monitor, "only when hv runs nested"),
        (Env::Native, ..) => h.skip(monitor, "only under hv"),
    }
    for &(leaf, what) in EMPTY {
        let values = read(leaf, 0);
        h.check_under_hv(what, || values == [0; 4]);
    }
    let [xcr0, _, _, xcr0_high] = read(LEAF_XSAVE, 0);
    let [_, _, xss, xss_high] = read(LEAF_XSAVE, 1);
    h.check_under_hv(
        "leaf 0xd lists only the XSAVE components that hv allows",
        || xcr0 & !XCR0_COMPONENTS == 0 && xss & !XSS_COMPONENTS == 0 && xcr0_high | xss_high == 0,
    );
    let allowed = XCR0_COMPONENTS | XSS_COMPONENTS;
    h.check_under_hv(
        "leaf 0xd's subleaves of other components read zeros",
        || {
            (2..64)
                .filter(|&component| component >= 32 || allowed & 1 << component == 0)
                .all(|component| read(LEAF_XSAVE, component) == [0; 4])
        },
    );
    let vendor = x86::cpuid(LEAF_VENDOR, 0);
    let signed = [vendor.ebx, vendor.ecx, vendor.edx] == SIGNATURE;
    if h.env() == Env::Hv {
        h.check("hv's discovery leaves are present", signed);
    } else {
        h.check("hv's discovery leaves are absent", !signed);
    }
    h.check_under_hv(
        "hv's features leaf reports stage B, its own local APICs for children, their timers' \
         frequency, the registers of the events that it holds for a stage A VP and of a stage B \
         VP's latched INIT and SIPI, and nothing else",
        || {
            let stage_b = Features::APIC.0 | Features::APIC_FREQUENCY.0;
            let own = Features::HELD_EVENTS.0 | Features::LATCHED_INIT_SIPI.0;
            let features = x86::cpuid(LEAF_FEATURES, 0);
            [features.eax, features.ebx, features.ecx, features.edx] == [stage_b | own, 0, 0, 0]
        },
    );
    h.check_under_hv(
        "hv's discovery leaves reach the fast-path leaf, which reports the hypercall page, the \
         remote flush, the VP index, reference time where the TSC runs faster than 10 MHz, and the \
         MTRRs",
        || {
            let fast = x86::cpuid(LEAF_FAST_PATHS, 0).eax;
            let frequency = x86::cpuid(LEAF_FREQUENCY, 0);
            let hz = u64::from(frequency.eax) | u64::from(frequency.ebx) << 32;
            let time = if hz > 10_000_000 { REFERENCE_TIME } else { 0 };
            vendor.eax == LEAF_FAST_PATHS
                && fast == HYPERCALL_PAGE | REMOTE_FLUSH | VP_INDEX | time | MTRRS
        },
    );
    let cap = match cmdline::value(h.boot().cmdline, b"partitions") {
        Some(value) => core::str::from_utf8(value)
            .ok()
            .and_then(|value| value.parse().ok()),
        None => Some(DEFAULT_PARTITIONS),
    };
    h.check_under_hv(
        "hv's limits leaf reports hv.toml's partition cap, the root's included",
        || Some(x86::cpuid(LEAF_LIMITS, 0).ecx) == cap,
    );
}

/// Whether the processor is of an AMD model whose RDSEED may return a number that isn't random, by
/// the lists of hv-vp's `Enumerated::rdseed_broken`: Zen 5, and Zen 2's model 47h.
fn rdseed_broken() -> bool {
    let signature = x86::cpuid(1, 0).eax;
    let family = (signature >> 8 & 0xf) + (signature >> 20 & 0xff);
    let model = signature >> 4 & 0xf | signature >> 12 & 0xf0;
    let zen5 = matches!(model, 0x00..=0x2f | 0x40..=0x4f | 0x60..=0x7f | 0xd0..=0xd7);
    x86::vmmcall() && (family == 0x1a && zen5 || family == 0x17 && model == 0x47)
}
