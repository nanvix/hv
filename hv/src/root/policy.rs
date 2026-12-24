// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's policies on each CPU (`hv_vp::root::Policy`): the configuration of its CPUID view,
//! the CPU's MSR values that its MSR policy reports or keeps, its port policy, the XCR0 states
//! that its CPUID view reports, hv's discovery leaves, and whether the backend enters a vCPU in
//! the HLT activity state (docs/architecture/root-partition.md).
//! The bootstrap processor finds the platform's part at boot (`Facts`), and each CPU reads its
//! own values as it starts its root vCPU.

use hv_abi::discovery::{
    Features, GUEST_WIDTH, LEAF_FAST_PATHS, LEAF_MAX, MAX_VPS, Privileges, SIGNATURE, VERSION,
};
use hv_acpi::fadt::Fadt;
use hv_acpi::root_view::AcpiMemory;
use hv_acpi::sleep::controls;
use hv_ept::root::GPA_END;
use hv_intrinsics::{cpu, msr};
use hv_partition::partition::fast_paths;
use hv_partition::root::cpuid::{self, Regs};
use hv_partition::root::io::{self, Pm1};
use hv_partition::root::msr::{Config as MsrConfig, Env, Vendor};
use hv_virt::caps::Caps;
use hv_vp::root::Policy;

use crate::backend::RootBackend;
use crate::hypercall::STAGE_B;
use crate::log::error;
use crate::percpu::{self, PerCpu, Role};
use crate::{mitigation, stop};

/// The MSRs that the root's MSR policy reports or keeps.
const IA32_APIC_BASE: u32 = 0x1b;
const IA32_FEATURE_CONTROL: u32 = 0x3a;
const IA32_ARCH_CAPABILITIES: u32 = 0x10a;
const IA32_CORE_CAPABILITIES: u32 = 0xcf;
const IA32_MISC_ENABLE: u32 = 0x1a0;

/// CPUID.(EAX=07H,ECX=0):EDX's bits that enumerate IA32_ARCH_CAPABILITIES and
/// IA32_CORE_CAPABILITIES, and CPUID.(EAX=0DH,ECX=1):EAX's that enumerates XSAVES.
const ARCH_CAPABILITIES: u32 = 1 << 29;
const CORE_CAPABILITIES: u32 = 1 << 30;
const XSAVES: u32 = 1 << 3;

/// The features that discovery's features leaf reports: the held events' registers, and stage B
/// with its timers' frequency and its latches' register where the platform runs it, from the
/// constant that hv's hypercall glue passes the partition table (`hypercall::STAGE_B`).
const FEATURES: Features = if STAGE_B {
    Features(
        Features::HELD_EVENTS.0
            | Features::APIC.0
            | Features::APIC_FREQUENCY.0
            | Features::LATCHED_INIT_SIPI.0,
    )
} else {
    Features::HELD_EVENTS
};

// Where the root's CPUID caps the physical-address width, it's what the root's identity tables map.
const _: () = assert!(1 << cpuid::ADDRESS_BITS == GPA_END);

/// Whether the root's CPUID view hides CET (`cpuid::Config::hide_cet`) under a backend whose MSRs are
/// `vendor`'s, whose CR4 bit hv then owns (`hv_partition::root::cr::cr4_mask`): VMX's root keeps its
/// CET; under SVM, v0 hides it (M8).
pub(super) const fn hide_cet(vendor: Vendor) -> bool {
    matches!(vendor, Vendor::Amd)
}

/// What the root's policies need of the platform, which the bootstrap processor finds at boot.
#[derive(Clone, Copy)]
pub struct Facts {
    /// The root's port policy: the UART of hv's serial console, and the ACPI sleep controls.
    pub io: io::Config,
    /// The TSC's frequency in Hz, which the discovery leaves report.
    pub tsc_hz: u64,
    /// The most partitions that hv hosts, the root's included, as hv set it at boot from
    /// `hv.toml` (`HvMemory::partition_cap`), which the limits leaf reports.
    pub partition_cap: u32,
}

/// The root's port policy, for hv's serial console on the UART at base port `serial_port`, none if
/// 0, as hv's log drives it, the sleep controls that hv-acpi's verified `controls::find` finds in
/// the FADT `fadt`, whose DSDT `memory` holds, and the PCI functions that hv hides, `hidden`: the
/// IOMMUs' on AMD-Vi (`amdvi::Iommus::hiding`), none on VT-d. Stops hv where `find` refuses a
/// register that requests a sleep state, which the policy couldn't police, or two for one PM1
/// control block, and logs the refusal's line.
pub fn io(
    serial_port: u16,
    fadt: Option<&Fadt>,
    memory: &impl AcpiMemory,
    hidden: &'static [u16],
) -> io::Config {
    let found = match fadt.map(|fadt| controls::find(memory, fadt)) {
        Some(Ok(found)) => Some(found),
        Some(Err(refusal)) => stop::fatal(|| error!("{refusal}")),
        None => None,
    };
    let pm1 = |pm1: Option<controls::Pm1>| {
        pm1.map(|pm1| Pm1 {
            port: pm1.port,
            len: u16::from(pm1.len),
        })
    };
    io::Config {
        console: (serial_port != 0).then_some(serial_port),
        pm1a: found.and_then(|found| pm1(found.pm1a)),
        pm1b: found.and_then(|found| pm1(found.pm1b)),
        s5: found.and_then(|found| found.s5),
        smi: found.and_then(|found| found.smi).map(|smi| io::Smi {
            port: smi.port,
            s4bios: smi.s4bios,
        }),
        hidden,
    }
}

/// The root's policies on this CPU, `cpu`, under backend `K`, with the platform's `facts`, the
/// capabilities `caps` that the CPUs share, and the MSR policy's `msr_config`, which built the
/// root's intercept filter (`root::share`): the MSRs are `K`'s vendor's (`RootBackend::VENDOR`), and
/// the root's CPUs are those that run guests under `K`.
pub fn new<K: RootBackend>(
    cpu: &PerCpu,
    facts: &Facts,
    caps: &Caps,
    msr_config: MsrConfig,
) -> Policy {
    let vendor = K::VENDOR;
    let config = cpuid::Config {
        hide_monitor: caps.forced.mwait || caps.forced.monitor,
        rdtscp: caps.native.rdtscp,
        invpcid: caps.native.invpcid,
        xsaves: caps.native.xsaves,
        user_wait: caps.native.user_wait,
        hide_cet: hide_cet(vendor),
        // AMD's MSR table, unlike Intel's, denies IA32_TSC_DEADLINE and IA32_TSC_ADJUST.
        hide_tsc_msrs: matches!(vendor, Vendor::Amd),
        hide_rdseed: mitigation::rdseed_broken(),
        // SVM's nested walk may ignore the bits past its reach, where VMX's faults.
        cap_addresses: matches!(vendor, Vendor::Amd),
        topology: topology(cpu, K::runs_guests),
        ext_topology: ext_topology(cpu, K::runs_guests),
    };
    let max = cpu::cpuid(0, 0).eax;
    let view = |leaf: u32, subleaf: u32| {
        let native = if leaf <= max {
            let r = cpu::cpuid(leaf, subleaf);
            Regs {
                eax: r.eax,
                ebx: r.ebx,
                ecx: r.ecx,
                edx: r.edx,
            }
        } else {
            Regs {
                eax: 0,
                ebx: 0,
                ecx: 0,
                edx: 0,
            }
        };
        cpuid::view(leaf, subleaf, native, 0, config)
    };
    let states = view(0xd, 0);
    let supervisor = view(0xd, 1);
    let xss = (supervisor.eax & XSAVES != 0)
        .then(|| (u64::from(supervisor.edx) << 32) | u64::from(supervisor.ecx));
    let leaf7 = view(7, 0).edx;
    // AMD's processors have neither IA32_FEATURE_CONTROL nor IA32_MISC_ENABLE, whose reads AMD's
    // table refuses with #GP (`hv_partition::root::msr`), so their values there go unused.
    let intel = matches!(vendor, Vendor::Intel);
    // SAFETY: every processor with VMX, Intel's, has IA32_FEATURE_CONTROL and IA32_MISC_ENABLE, which
    // hv reads only there, every processor has IA32_APIC_BASE, CPUID enumerates the capability MSRs
    // read here, and reading them has no side effect.
    let msr = unsafe {
        Env {
            feature_control: if intel {
                msr::read(IA32_FEATURE_CONTROL)
            } else {
                0
            },
            arch_capabilities: if cpu::cpuid(7, 0).edx & ARCH_CAPABILITIES != 0 && max >= 7 {
                msr::read(IA32_ARCH_CAPABILITIES)
            } else {
                0
            },
            core_capabilities: (leaf7 & CORE_CAPABILITIES != 0 && max >= 7)
                .then(|| msr::read(IA32_CORE_CAPABILITIES)),
            misc_enable: if intel {
                msr::read(IA32_MISC_ENABLE)
            } else {
                0
            },
            apic_base: msr::read(IA32_APIC_BASE),
            xss,
        }
    };
    Policy {
        cpuid: config,
        msr,
        msr_config,
        io: facts.io,
        xcr0: (u64::from(states.edx) << 32) | u64::from(states.eax),
        discovery: discovery(facts.tsc_hz, facts.partition_cap),
        halt_state: caps.halt_state,
    }
}

/// hv's discovery leaves, 4000_0000H to 4000_0006H, for a TSC of `tsc_hz` Hz and a cap of
/// `partition_cap` partitions (hv-abi's `discovery`, and hv-spec's `abi::discovery` with the
/// enlightenments' fast paths that hv has at that frequency, hv-partition's verified `fast_paths`,
/// and the platform's stage, `hypercall::STAGE_B`, both of which the table's refinement gives the
/// platform): the features leaf reports the held events' registers, and stage B where the platform
/// runs it (`FEATURES`), the root may make every call, and the highest leaf is the fast-path leaf
/// where hv has a fast path.
fn discovery(tsc_hz: u64, partition_cap: u32) -> [Regs; 7] {
    let regs = |eax, ebx, ecx, edx| Regs { eax, ebx, ecx, edx };
    let paths = fast_paths(tsc_hz);
    let highest = if paths != 0 {
        LEAF_FAST_PATHS
    } else {
        LEAF_MAX
    };
    [
        regs(highest, SIGNATURE[0], SIGNATURE[1], SIGNATURE[2]),
        regs(VERSION, 0, 0, 0),
        regs(FEATURES.0, 0, 0, 0),
        regs(Privileges::ROOT.0, 0, 0, 0),
        regs(MAX_VPS, GUEST_WIDTH, partition_cap, 0),
        regs(tsc_hz as u32, (tsc_hz >> 32) as u32, 0, 0),
        // The fast-path leaf's EAX holds every fast path's bit: `fast_paths` keeps to hv-abi's list.
        regs(paths as u32, 0, 0, 0),
    ]
}

/// For each topology level type, 1 (SMT) to 6 (die group), that CPUID leaf 1FH, or else 0BH,
/// lists, the number of the root's logical processors in `cpu`'s domain at that level (`peers`).
/// 0 for the others keeps the CPU's own counts. The processor has a leaf where the maximum basic
/// leaf reaches it and its subleaf 0 reports a nonzero EBX[15:0], as the SDM detects leaves 1FH and
/// 0BH: a processor may report 1FH empty and list its topology in 0BH.
fn topology(cpu: &PerCpu, runs_guests: fn(u32) -> bool) -> [u16; 6] {
    let mut counts = [0; 6];
    let max = cpu::cpuid(0, 0).eax;
    let listed = |leaf: u32| max >= leaf && cpu::cpuid(leaf, 0).ebx & 0xffff != 0;
    let Some(leaf) = [0x1f, 0xb].into_iter().find(|&leaf| listed(leaf)) else {
        return counts;
    };
    for subleaf in 0..u32::from(u8::MAX) {
        let r = cpu::cpuid(leaf, subleaf);
        let level = (r.ecx >> 8) & 0xff;
        if level == 0 {
            break;
        }
        if (1..=6).contains(&level) {
            counts[(level - 1) as usize] = peers(cpu, r.eax & 0x1f, runs_guests);
        }
    }
    counts
}

/// For each level type of AMD's extended topology leaf 8000_0026H, 1 (core) to 4 (socket), the
/// number of the root's logical processors in `cpu`'s domain at that level (`peers`), as for 0BH.
/// The processor has the leaf where the maximum extended leaf reaches it and its subleaf 0 reports
/// a nonzero EBX[15:0]; elsewhere, as on Intel's processors, the counts are 0 and keep the CPU's.
fn ext_topology(cpu: &PerCpu, runs_guests: fn(u32) -> bool) -> [u16; 4] {
    const LEAF: u32 = 0x8000_0026;
    let mut counts = [0; 4];
    if cpu::cpuid(0x8000_0000, 0).eax < LEAF || cpu::cpuid(LEAF, 0).ebx & 0xffff == 0 {
        return counts;
    }
    for subleaf in 0..u32::from(u8::MAX) {
        let r = cpu::cpuid(LEAF, subleaf);
        let level = (r.ecx >> 8) & 0xff;
        if level == 0 {
            break;
        }
        if (1..=4).contains(&level) {
            counts[(level - 1) as usize] = peers(cpu, r.eax & 0x1f, runs_guests);
        }
    }
    counts
}

/// The root's logical processors whose x2APIC IDs agree with `cpu`'s above bit `shift`: the CPUs
/// that run root vCPUs, the root-role CPUs that run guests (`runs_guests`, the backend's).
fn peers(cpu: &PerCpu, shift: u32, runs_guests: fn(u32) -> bool) -> u16 {
    percpu::cpus()
        .iter()
        .filter(|c| {
            c.role == Role::Root
                && runs_guests(c.index)
                && c.apic_id >> shift == cpu.apic_id >> shift
        })
        .count() as u16
}
