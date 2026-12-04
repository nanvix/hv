// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's policies on each CPU (`hv_vp::root::Policy`): the configuration of its CPUID view,
//! the CPU's MSR values that its MSR policy reports or keeps, its port policy, the XCR0 states
//! that its CPUID view reports, hv's discovery leaves, and whether the backend enters a vCPU in
//! the HLT activity state (docs/architecture/root-partition.md).
//! The bootstrap processor finds the platform's part at boot (`Facts`), and each CPU reads its
//! own values as it starts its root vCPU.

use hv_abi::discovery::{GUEST_WIDTH, LEAF_MAX, MAX_VPS, Privileges, SIGNATURE, VERSION};
use hv_acpi::fadt::{self, Fadt};
use hv_acpi::gas::{self, GenericAddress};
use hv_acpi::root_view::AcpiMemory;
use hv_acpi::sdt;
use hv_acpi::sleep::{self, S5};
use hv_intrinsics::{cpu, msr};
use hv_partition::root::cpuid::{self, Regs};
use hv_partition::root::io::{self, Pm1};
use hv_partition::root::msr::Env;
use hv_virt::caps::Caps;
use hv_vp::root::Policy;

use crate::log::error;
use crate::percpu::{self, PerCpu, Role};
use crate::{stop, vmx};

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
/// 0, as hv's log drives it, and the FADT `fadt`, whose DSDT `memory` holds. Stops hv where the
/// policy couldn't police a register that requests a sleep state: a sleep control register
/// (hardware-reduced ACPI), whose layout it doesn't know, in any address space; a PM1 control
/// register outside I/O space; one shorter than ACPI allows, whose byte that requests a sleep
/// state it couldn't tell; or a PM1 control register or SMI command port past port FFFFh, which
/// names no port that it could police. The firmware's S4BIOS request goes through the SMI command
/// port, which the policy polices wherever the FADT names one.
pub fn io(serial_port: u16, fadt: Option<&Fadt>, memory: &impl AcpiMemory) -> io::Config {
    let mut config = io::Config {
        console: (serial_port != 0).then_some(serial_port),
        pm1a: None,
        pm1b: None,
        s5: None,
        smi: None,
    };
    if let Some(reg) = fadt
        .and_then(|f| f.sleep_control_reg)
        .filter(|reg| reg.address != 0)
    {
        stop::fatal(|| {
            error!(
                "hv refuses to start: the FADT's SLEEP_CONTROL_REG, at {:#x} in address space {}, \
                 is a sleep register that hv doesn't police",
                reg.address, reg.space_id
            )
        });
    }
    let Some(fadt) = fadt.filter(|f| f.flags & fadt::HW_REDUCED_ACPI == 0) else {
        return config;
    };
    let len = u16::from(fadt.pm1_cnt_len);
    config.pm1a = pm1(
        "X_PM1a_CNT_BLK",
        fadt.pm1a_cnt_blk,
        fadt.x_pm1a_cnt_blk,
        len,
    );
    config.pm1b = pm1(
        "X_PM1b_CNT_BLK",
        fadt.pm1b_cnt_blk,
        fadt.x_pm1b_cnt_blk,
        len,
    );
    if (config.pm1a.is_some() || config.pm1b.is_some()) && len < 2 {
        stop::fatal(|| error!("hv refuses to start: PM1_CNT_LEN is {len}"));
    }
    let Ok(smi_cmd) = u16::try_from(fadt.smi_cmd) else {
        stop::fatal(|| {
            error!(
                "hv refuses to start: the FADT's SMI_CMD, {:#x}, isn't an I/O port",
                fadt.smi_cmd
            )
        });
    };
    config.smi = (smi_cmd != 0).then_some(io::Smi {
        port: smi_cmd,
        s4bios: fadt.s4bios_req,
    });
    let dsdt = match fadt.x_dsdt {
        Some(address) if address != 0 => address,
        _ => u64::from(fadt.dsdt),
    };
    let table = memory
        .bytes_at(dsdt)
        .and_then(|bytes| sdt::validate(bytes, *b"DSDT", sdt::HEADER_LEN).ok());
    if let Some(table) = table
        && let S5::Types { a, b } = sleep::s5(&table[sdt::HEADER_LEN..])
    {
        config.s5 = Some((a, b));
    }
    config
}

/// A PM1 control register of `len` bytes, at the I/O port that the FADT's extended field
/// `extended`, which the FADT calls `name`, gives, or else its legacy field `legacy`: none if
/// neither names one. Stops hv if the extended field names a register outside I/O space, or one
/// that starts past its first port's bit 0, which the port policy couldn't police: it reads SLP_EN
/// in the register's second byte. Stops hv too if the field names a port past FFFFh, which isn't
/// an I/O port: the firmware's register is then one that hv can't know.
fn pm1(name: &str, legacy: u32, extended: Option<GenericAddress>, len: u16) -> Option<Pm1> {
    let (port, field) = match extended {
        Some(block) if block.address != 0 => {
            if block.space_id != gas::SYSTEM_IO {
                stop::fatal(|| {
                    error!(
                        "hv refuses to start: the FADT's {name}, at {:#x} in address space {}, is \
                         a sleep register that hv doesn't police",
                        block.address, block.space_id
                    )
                });
            }
            if block.bit_offset != 0 {
                stop::fatal(|| {
                    error!(
                        "hv refuses to start: the FADT's {name}, at port {:#x}, starts at bit {}, \
                         a sleep register that hv doesn't police",
                        block.address, block.bit_offset
                    )
                });
            }
            (block.address, name)
        }
        _ => (u64::from(legacy), name.trim_start_matches("X_")),
    };
    if port == 0 {
        return None;
    }
    let Ok(port) = u16::try_from(port) else {
        stop::fatal(|| {
            error!("hv refuses to start: the FADT's {field}, {port:#x}, isn't an I/O port")
        });
    };
    Some(Pm1 { port, len })
}

/// The root's policies on this CPU, `cpu`, with the platform's `facts` and the capabilities
/// `caps` that the CPUs share.
pub fn new(cpu: &PerCpu, facts: &Facts, caps: &Caps) -> Policy {
    let config = cpuid::Config {
        hide_monitor: caps.forced.mwait || caps.forced.monitor,
        rdtscp: caps.native.rdtscp,
        invpcid: caps.native.invpcid,
        xsaves: caps.native.xsaves,
        user_wait: caps.native.user_wait,
        topology: topology(cpu),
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
    // SAFETY: every processor with VMX has IA32_FEATURE_CONTROL, IA32_MISC_ENABLE, and
    // IA32_APIC_BASE, CPUID enumerates the capability MSRs read here, and reading them has no side
    // effect.
    let msr = unsafe {
        Env {
            feature_control: msr::read(IA32_FEATURE_CONTROL),
            arch_capabilities: if cpu::cpuid(7, 0).edx & ARCH_CAPABILITIES != 0 && max >= 7 {
                msr::read(IA32_ARCH_CAPABILITIES)
            } else {
                0
            },
            core_capabilities: (leaf7 & CORE_CAPABILITIES != 0 && max >= 7)
                .then(|| msr::read(IA32_CORE_CAPABILITIES)),
            misc_enable: msr::read(IA32_MISC_ENABLE),
            apic_base: msr::read(IA32_APIC_BASE),
            xss,
        }
    };
    Policy {
        cpuid: config,
        msr,
        io: facts.io,
        xcr0: (u64::from(states.edx) << 32) | u64::from(states.eax),
        discovery: discovery(facts.tsc_hz, facts.partition_cap),
        halt_state: caps.halt_state,
    }
}

/// hv's discovery leaves, 4000_0000H to 4000_0005H, for a TSC of `tsc_hz` Hz and a cap of
/// `partition_cap` partitions (hv-abi's `discovery`, and hv-spec's `abi::discovery` without fast
/// paths): v0 offers no features, and the root may make every call.
fn discovery(tsc_hz: u64, partition_cap: u32) -> [Regs; 6] {
    let regs = |eax, ebx, ecx, edx| Regs { eax, ebx, ecx, edx };
    [
        regs(LEAF_MAX, SIGNATURE[0], SIGNATURE[1], SIGNATURE[2]),
        regs(VERSION, 0, 0, 0),
        regs(0, 0, 0, 0),
        regs(Privileges::ROOT.0, 0, 0, 0),
        regs(MAX_VPS, GUEST_WIDTH, partition_cap, 0),
        regs(tsc_hz as u32, (tsc_hz >> 32) as u32, 0, 0),
    ]
}

/// For each topology level type, 1 (SMT) to 6 (die group), that CPUID leaf 1FH, or else 0BH,
/// lists, the number of the root's logical processors in `cpu`'s domain at that level: the CPUs
/// that run root vCPUs, the root-role CPUs that run guests (`vmx::runs_guests`), whose x2APIC IDs
/// agree with `cpu`'s above the level's shift. 0 for the others keeps the CPU's own counts. The
/// processor has a leaf where the maximum basic leaf reaches it and its subleaf 0 reports a nonzero
/// EBX[15:0], as the SDM detects leaves 1FH and 0BH: a processor may report 1FH empty and list its
/// topology in 0BH.
fn topology(cpu: &PerCpu) -> [u16; 6] {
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
        let shift = r.eax & 0x1f;
        if (1..=6).contains(&level) {
            let peers = percpu::cpus()
                .iter()
                .filter(|c| {
                    c.role == Role::Root
                        && vmx::runs_guests(c.index)
                        && c.apic_id >> shift == cpu.apic_id >> shift
                })
                .count();
            counts[(level - 1) as usize] = peers as u16;
        }
    }
    counts
}
