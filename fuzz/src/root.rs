// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `root` target: hv-partition's root policies (`hv_partition::root`), on what the root does
//! and what its CPU reports. A run checks each policy's answers against a model of what
//! docs/architecture/root-partition.md says the root may see and do. The model has its own masks,
//! with the SDM's bit positions, rather than the policies' constants or specifications, so that a
//! policy whose specification drifts from the document fails here:
//! - CPUID: the CPU's own results, minus VMX, SMX, the hypervisor bit, and the other features that
//!   hv hides, AMD's among them, with INVPCID, WAITPKG, RDPID, and RDTSCP unless the backend
//!   enables them, MONITOR and MWAIT where their exits are forced, CET where the backend hides it, the
//!   TSC-deadline timer and TSC_ADJUST where the MSR policy denies their MSRs, and RDSEED where a
//!   CPU's may return a number that isn't random; performance monitoring has at most the version and
//!   the counters that the MSR policy serves; the hypervisor range, the hidden features' own
//!   leaves, and the hidden XSAVE states' subleaves read as zero; XCR0 and IA32_XSS offer the
//!   allowlisted states only; IA32_ARCH_CAPABILITIES is enumerated; OSXSAVE and OSPKE follow the
//!   root's CR4; and the topology leaves count the root's processors where a count is configured;
//! - CR0 and CR4: the root runs with its CR0 with NE set, and with its CR4 with VMXE set and SMXE,
//!   UINTR, and FRED clear, and reads back the CR4 that it loaded, with hv's bits clear;
//! - GETSEC, the VMX instructions, MONITOR, and MWAIT raise #UD, INVD runs as WBINVD, HLT halts
//!   the root's vCPU, and a triple fault resets the platform;
//! - XSETBV loads XCR0 with any value that the SDM allows of the states that the root's CPUID view
//!   reports, and raises #GP for any other value or XCR;
//! - the MSRs, and the MTRRs through the root's shadow: see `msrs`;
//! - port I/O: see `io`.

use arbitrary::Arbitrary;
use hv_partition::root::cpuid::{self, Regs, view};
use hv_partition::root::cr::{actual_cr0, actual_cr4, visible_cr4};
use hv_partition::root::exits::{self, Effect, Exit, decide};

pub(crate) mod io;
pub(crate) mod msrs;
pub(crate) mod seeds;
#[cfg(test)]
mod tests;

use io::{Latch, Port, Ports, Size};
use msrs::{Boot, Env, Msr};
pub use seeds::seeds;

/// A register's bits `bits`.
const fn mask(bits: &[u32]) -> u32 {
    let mut mask = 0;
    let mut i = 0;
    while i < bits.len() {
        mask |= 1 << bits[i];
        i += 1;
    }
    mask
}

// What the root's CPUID view hides, as root-partition.md lists it ("CPUID policy"), by leaf and
// register, with the SDM's bit positions (Vol. 2A, CPUID).
/// 01H:ECX: DTES64, DS-CPL, VMX, SMX, silicon debug, DCA, and the hypervisor bit; EDX: the debug
/// store.
const LEAF1_ECX: u32 = mask(&[2, 4, 5, 6, 11, 18, 31]);
const LEAF1_EDX: u32 = mask(&[21]);
/// 06H:EAX: HDC, fast IA32_HWP_REQUEST access, HFI, Thread Director, whose classes (ECX[15:8]) are
/// hidden too, as is HFI's enumeration (EDX), and HFI's initialization table.
const LEAF6_EAX: u32 = mask(&[13, 18, 19, 23, 25]);
/// 07H.0:EBX: SGX, RDT monitoring, MPX, RDT allocation, and Processor Trace; ECX: bus-lock
/// detection, ENQCMD, and SGX launch control; EDX: user interrupts, TSX force-abort, PCONFIG, and
/// the architectural LBRs.
const LEAF7_EBX: u32 = mask(&[2, 12, 14, 15, 25]);
const LEAF7_ECX: u32 = mask(&[24, 29, 30]);
const LEAF7_EDX: u32 = mask(&[5, 13, 18, 19]);
/// 07H.1: leaf 23H, FRED, HRESET, and MSRLIST (EAX); PPIN and PBNDKB (EBX); asymmetric RDT
/// monitoring and allocation, MSR_IMM, the immediate forms of RDMSR and WRMSRNS, and
/// IA32_SOC_CAPABILITIES (ECX); and the user interrupts' MSRs, USER_MSR, APX, and static lockstep
/// (EDX).
const LEAF7_1: Regs = Regs {
    eax: mask(&[8, 17, 22, 27]),
    ebx: mask(&[0, 1]),
    ecx: mask(&[0, 1, 5, 8]),
    edx: mask(&[13, 15, 21, 24]),
};
/// 19H:EBX: Key Locker's IWKey backup.
const LEAF19_EBX: u32 = mask(&[4]);
/// AMD's, which root-partition.md lists under "AMD's (M8)", with the APM's bit positions (Vol. 3,
/// E.4). 80000001H:ECX: SVM, OSVW, IBS, SKINIT, the watchdog timer, LWP, NodeId, the data-fabric
/// counters, the breakpoint address masks, PerfTsc, the LLC counters, MONITORX, and AddrMaskExt.
/// 80000007H: hardware asserts and the MCA query MSRs (EBX), and ProcFeedbackInterface and
/// ProcPowerReporting (EDX). 80000008H:EBX: IRPERF, INVLPGB, RDPRU, QoS's bandwidth enforcement,
/// MCOMMIT, interruptible WBINVD, INVLPGB's nested pages, PPIN, SSBD through VIRT_SPEC_CTRL, and
/// branch sampling. 80000021H: Upper Address Ignore, the prefetch control, CPUID faulting, the
/// FP512 downgrade, workload classification, Upper Address Ignore's Version 2, and the SRSO fix
/// (EAX), and the thread's patch level and the report of one FP width for every core (ECX).
/// 80000022H: the LBR stack and its freeze (EAX), every EBX field but the number of core counters
/// (bits 3:0), and the memory controllers' mask (all of ECX).
const EXT1_ECX: u32 = mask(&[2, 9, 10, 12, 13, 15, 19, 24, 26, 27, 28, 29, 30]);
const EXT7_EBX: u32 = mask(&[2, 15]);
const EXT7_EDX: u32 = mask(&[11, 12]);
const EXT8_EBX: u32 = mask(&[1, 3, 4, 6, 8, 13, 21, 23, 25, 31]);
const EXT21_EAX: u32 = mask(&[7, 13, 17, 21, 22, 26, 31]);
const EXT21_ECX: u32 = mask(&[3, 10]);
const EXT22_EAX: u32 = mask(&[1, 2]);
const EXT22_EBX: u32 = mask(&[0, 1, 2, 3]);
/// CET's, which the view hides where the backend doesn't switch CET's state: 07H.0's shadow
/// stacks (ECX) and indirect-branch tracking (EDX), 07H.1's supervisor shadow stacks (EDX), and its
/// IA32_XSS states.
const CET_SS: u32 = 1 << 7;
const CET_IBT: u32 = 1 << 20;
const CET_SSS: u32 = 1 << 18;
const XSS_CET: u32 = mask(&[11, 12]);
/// The TSC-deadline timer (01H:ECX) and IA32_TSC_ADJUST (07H.0:EBX), which the view hides where
/// the MSR policy denies their MSRs, as AMD's table does.
const TSC_DEADLINE: u32 = 1 << 24;
const TSC_ADJUST: u32 = 1 << 1;
/// RDSEED (07H.0:EBX), which the view hides where a CPU's may return a number that isn't random.
const RDSEED: u32 = 1 << 18;
/// The leaves of hidden features, which read as zero: DCA's, RDT's, SGX's, Processor Trace's,
/// PCONFIG's, the architectural LBRs', HRESET's, performance monitoring's 23H, asymmetric RDT's,
/// SVM's, IBS's, LWP's, memory encryption's three, and QoS's extensions'.
const HIDDEN_LEAVES: [u32; 18] = [
    0x9,
    0xf,
    0x10,
    0x12,
    0x14,
    0x1b,
    0x1c,
    0x20,
    0x23,
    0x27,
    0x28,
    0x8000_000a,
    0x8000_001b,
    0x8000_001c,
    0x8000_001f,
    0x8000_0020,
    0x8000_0023,
    0x8000_0025,
];

/// The XSAVE states that XCR0 offers: x87, SSE, AVX, AVX-512's opmask, ZMM_Hi256, and Hi16_ZMM,
/// PKRU, and AMX's TILECFG and TILEDATA; and those that IA32_XSS offers where the root can execute
/// XSAVES: CET's user and supervisor states, and HWP's.
const XCR0_STATES: u32 = mask(&[0, 1, 2, 5, 6, 7, 9, 17, 18]);
const XSS_STATES: u32 = mask(&[11, 12, 16]);

/// What the backend may enable: 01H:ECX's MONITOR, with MWAIT's own bit in 07H.1:EDX, 07H.0's
/// INVPCID (EBX), WAITPKG and RDPID (ECX), 0DH.1:EAX's XSAVES, and 80000001H:EDX's RDTSCP.
const MONITOR: u32 = 1 << 3;
const MWAIT: u32 = 1 << 23;
const INVPCID: u32 = 1 << 10;
const WAITPKG: u32 = 1 << 5;
const RDPID: u32 = 1 << 22;
const XSAVES: u32 = 1 << 3;
const RDTSCP: u32 = 1 << 27;

/// 01H:ECX's OSXSAVE and 07H.0:ECX's OSPKE, which reflect CR4.OSXSAVE and CR4.PKE; and 07H.0:EDX's
/// IA32_ARCH_CAPABILITIES.
const OSXSAVE: u32 = 1 << 27;
const OSPKE: u32 = 1 << 4;
const CR4_OSXSAVE: u64 = 1 << 18;
const CR4_PKE: u64 = 1 << 22;
const ARCH_CAPABILITIES: u32 = 1 << 29;

/// CR0.NE; and the CR4 bits that hv owns: VMXE, SMXE, UINTR, and FRED.
const CR0_NE: u64 = 1 << 5;
const CR4_VMXE: u64 = 1 << 13;
const CR4_OWNED: u64 = CR4_VMXE | (1 << 14) | (1 << 25) | (1 << 32);

/// A run: what the root does, in order, on a CPU whose MSRs and MTRRs the run sets as it goes.
#[derive(Arbitrary, Debug, Clone, PartialEq)]
pub struct Input {
    accesses: Vec<Access>,
}

/// One thing that the root does, or what the CPU has.
#[derive(Arbitrary, Debug, Clone, PartialEq)]
enum Access {
    /// CPUID leaf `leaf`, subleaf `subleaf`, on a CPU whose own results are `native`, while the
    /// root's CR4 is `cr4`.
    Cpuid {
        config: Config,
        leaf: Leaf,
        subleaf: Subleaf,
        native: [u32; 4],
        cr4: u64,
    },
    /// The root loads CR0 and CR4 with these values, as it sees them.
    Cr { cr0: u64, cr4: u64 },
    /// An instruction that exits to hv for a decision.
    Instruction(Instruction),
    /// XSETBV of `value` to the XCR that `ecx` names, on a CPU whose own XCR0 states are `native`
    /// (CPUID.(EAX=0DH,ECX=0):EDX:EAX).
    Xsetbv {
        config: Config,
        ecx: u32,
        value: u64,
        native: u64,
    },
    /// The CPU's MSRs that the MSR policy reports or checks, from here on. Until the first, they
    /// read as zero, with no IA32_CORE_CAPABILITIES and no IA32_XSS.
    Msrs(Env),
    /// The CPU's MTRRs at boot: the root's shadow MTRRs from here on. Until the first, and after
    /// one that hv can't make a shadow of, the MTRR accesses stop at the MSR policy.
    Mtrrs(Box<Boot>),
    /// RDMSR (`value` is `None`) or WRMSR of `value`.
    Msr { msr: Msr, value: Option<u64> },
    /// An access of `size` at `port`: an IN if `write` is `None` and an OUT of `write` otherwise,
    /// string I/O (INS or OUTS) if `string`, on a platform whose ports are `ports`, while hv holds
    /// CONFIG_ADDRESS as `latch`.
    Io {
        ports: Ports,
        port: Port,
        size: Size,
        write: Option<u32>,
        string: bool,
        latch: Latch,
    },
}

/// What the root's CPUID view depends on besides the CPU's results (`cpuid::Config`).
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
pub(crate) struct Config {
    pub(crate) hide_monitor: bool,
    pub(crate) rdtscp: bool,
    pub(crate) invpcid: bool,
    pub(crate) xsaves: bool,
    pub(crate) user_wait: bool,
    pub(crate) hide_cet: bool,
    pub(crate) hide_tsc_msrs: bool,
    pub(crate) hide_rdseed: bool,
    pub(crate) cap_addresses: bool,
    pub(crate) topology: [u16; 6],
    pub(crate) ext_topology: [u16; 4],
}

impl Config {
    pub(crate) fn cpuid(self) -> cpuid::Config {
        cpuid::Config {
            hide_monitor: self.hide_monitor,
            rdtscp: self.rdtscp,
            invpcid: self.invpcid,
            xsaves: self.xsaves,
            user_wait: self.user_wait,
            hide_cet: self.hide_cet,
            hide_tsc_msrs: self.hide_tsc_msrs,
            hide_rdseed: self.hide_rdseed,
            cap_addresses: self.cap_addresses,
            topology: self.topology,
            ext_topology: self.ext_topology,
        }
    }
}

/// A CPUID leaf.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
enum Leaf {
    /// One of the basic leaves, up to 28H.
    Basic(u8),
    /// One of the first leaves of the hypervisor range, at 4000_0000H.
    Hypervisor(u8),
    /// One of the extended leaves, 8000_0000H to 8000_0026H.
    Extended(u8),
    Any(u32),
}

impl Leaf {
    fn value(self) -> u32 {
        match self {
            Leaf::Basic(n) => u32::from(n % 0x29),
            Leaf::Hypervisor(n) => 0x4000_0000 | u32::from(n),
            Leaf::Extended(n) => 0x8000_0000 | u32::from(n % 0x27),
            Leaf::Any(leaf) => leaf,
        }
    }
}

/// A CPUID subleaf: one of the first 256, or any, since the root sets all of ECX.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
enum Subleaf {
    Low(u8),
    Any(u32),
}

impl Subleaf {
    fn value(self) -> u32 {
        match self {
            Subleaf::Low(n) => u32::from(n),
            Subleaf::Any(subleaf) => subleaf,
        }
    }
}

/// The instructions whose exits `exits::decide` answers.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
enum Instruction {
    Getsec,
    Vmx,
    Invd,
    Hlt,
    Monitor,
    Mwait,
    TripleFault,
}

/// Runs `input`'s accesses through the root's policies, and checks each.
pub fn run(input: Input) {
    let mut env = Env::default();
    let mut shadow = None;
    for access in input.accesses {
        match access {
            Access::Cpuid {
                config,
                leaf,
                subleaf,
                native: [eax, ebx, ecx, edx],
                cr4,
            } => {
                let native = Regs { eax, ebx, ecx, edx };
                check_cpuid(leaf.value(), subleaf.value(), native, cr4, config.cpuid());
            }
            Access::Cr { cr0, cr4 } => check_cr(cr0, cr4),
            Access::Instruction(instruction) => check_instruction(instruction),
            Access::Xsetbv {
                config,
                ecx,
                value,
                native,
            } => check_xsetbv(ecx, value, native, config.cpuid()),
            Access::Msrs(cpu) => env = cpu,
            Access::Mtrrs(boot) => shadow = boot.shadow(),
            Access::Msr { msr, value } => msrs::check(msr.value(), value, &env, shadow.as_mut()),
            Access::Io {
                ports,
                port,
                size,
                write,
                string,
                latch,
            } => io::check(port, size, write, string, &ports, latch),
        }
    }
}

/// The root's view of CPUID leaf `leaf`, subleaf `subleaf`, on a CPU whose own results are
/// `native`, while its CR4 is `cr4`, as root-partition.md states it.
fn expected(leaf: u32, subleaf: u32, native: Regs, cr4: u64, c: cpuid::Config) -> Regs {
    let zeros = Regs {
        eax: 0,
        ebx: 0,
        ecx: 0,
        edx: 0,
    };
    let unless = |enabled: bool, bits: u32| if enabled { 0 } else { bits };
    // `value` with `bits` set if `on`, and clear otherwise.
    let reflect = |value: u32, bits: u32, on: bool| if on { value | bits } else { value & !bits };
    let monitor = |bits: u32| if c.hide_monitor { bits } else { 0 };
    let cet = |bits: u32| if c.hide_cet { bits } else { 0 };
    let tsc = |bits: u32| if c.hide_tsc_msrs { bits } else { 0 };
    let xss = XSS_STATES & !cet(XSS_CET);
    let states = XCR0_STATES | if c.xsaves { xss } else { 0 };
    match (leaf, subleaf) {
        _ if leaf >> 28 == 4 || HIDDEN_LEAVES.contains(&leaf) || (leaf == 5 && c.hide_monitor) => {
            zeros
        }
        (1, _) => Regs {
            ecx: reflect(
                native.ecx & !(LEAF1_ECX | monitor(MONITOR) | tsc(TSC_DEADLINE)),
                OSXSAVE,
                cr4 & CR4_OSXSAVE != 0,
            ),
            edx: native.edx & !LEAF1_EDX,
            ..native
        },
        (6, _) => Regs {
            eax: native.eax & !LEAF6_EAX,
            ecx: native.ecx & !(0xff << 8),
            edx: 0,
            ..native
        },
        (7, 0) => {
            let ecx =
                LEAF7_ECX | unless(c.user_wait, WAITPKG) | unless(c.rdtscp, RDPID) | cet(CET_SS);
            let rdseed = if c.hide_rdseed { RDSEED } else { 0 };
            let ebx = LEAF7_EBX | unless(c.invpcid, INVPCID) | tsc(TSC_ADJUST) | rdseed;
            Regs {
                ebx: native.ebx & !ebx,
                ecx: reflect(native.ecx & !ecx, OSPKE, cr4 & CR4_PKE != 0),
                edx: (native.edx & !(LEAF7_EDX | cet(CET_IBT))) | ARCH_CAPABILITIES,
                ..native
            }
        }
        (7, 1) => Regs {
            eax: native.eax & !LEAF7_1.eax,
            ebx: native.ebx & !LEAF7_1.ebx,
            ecx: native.ecx & !LEAF7_1.ecx,
            edx: native.edx & !(LEAF7_1.edx | cet(CET_SSS) | monitor(MWAIT)),
        },
        // Performance monitoring: at most version 5, 8 general counters, and fixed counters 0 to 3.
        (0xa, _) => {
            let version = (native.eax & 0xff).min(5);
            let general = ((native.eax >> 8) & 0xff).min(8);
            Regs {
                eax: (native.eax >> 16 << 16) | (general << 8) | version,
                ecx: native.ecx & 0xf,
                edx: (native.edx >> 5 << 5) | (native.edx & 0x1f).min(4),
                ..native
            }
        }
        (0xd, 0) => Regs {
            eax: native.eax & XCR0_STATES,
            edx: 0,
            ..native
        },
        (0xd, 1) if c.xsaves => Regs {
            ecx: native.ecx & xss,
            edx: 0,
            ..native
        },
        (0xd, 1) => Regs {
            eax: native.eax & !XSAVES,
            ecx: 0,
            edx: 0,
            ..native
        },
        (0xd, state) if state >= 32 || states & (1 << state) == 0 => zeros,
        (0x19, _) => Regs {
            ebx: native.ebx & !LEAF19_EBX,
            ..native
        },
        (0xb | 0x1f, _) => {
            // EBX[15:0] counts the processors at the level type in ECX[15:8]: 1 (SMT) to 6 (die
            // group).
            let level = (native.ecx >> 8) & 0xff;
            match (1..=6)
                .contains(&level)
                .then(|| c.topology[level as usize - 1])
            {
                Some(count) if count != 0 => Regs {
                    ebx: (native.ebx & 0xffff_0000) | u32::from(count),
                    ..native
                },
                _ => native,
            }
        }
        (0x8000_0026, _) => {
            // Likewise by AMD's level types: 1 (core) to 4 (socket).
            let level = (native.ecx >> 8) & 0xff;
            match (1..=4)
                .contains(&level)
                .then(|| c.ext_topology[level as usize - 1])
            {
                Some(count) if count != 0 => Regs {
                    ebx: (native.ebx & 0xffff_0000) | u32::from(count),
                    ..native
                },
                _ => native,
            }
        }
        (0x8000_0001, _) => Regs {
            ecx: native.ecx & !EXT1_ECX,
            edx: native.edx & !unless(c.rdtscp, RDTSCP),
            ..native
        },
        (0x8000_0007, _) => Regs {
            ebx: native.ebx & !EXT7_EBX,
            edx: native.edx & !EXT7_EDX,
            ..native
        },
        (0x8000_0008, _) => {
            // EAX[7:0] is the physical-address width, of which the root's tables map 48 bits.
            let beyond = if c.cap_addresses {
                (native.eax & 0xff).saturating_sub(48)
            } else {
                0
            };
            Regs {
                eax: native.eax - beyond,
                ebx: native.ebx & !EXT8_EBX,
                ..native
            }
        }
        (0x8000_0021, _) => Regs {
            eax: native.eax & !EXT21_EAX,
            ecx: native.ecx & !EXT21_ECX,
            ..native
        },
        (0x8000_0022, _) => Regs {
            eax: native.eax & !EXT22_EAX,
            ebx: native.ebx & EXT22_EBX,
            ecx: 0,
            ..native
        },
        _ => native,
    }
}

/// Checks the root's view of CPUID leaf `leaf`, subleaf `subleaf`, on a CPU whose own results are
/// `native`, while its CR4 is `cr4`.
fn check_cpuid(leaf: u32, subleaf: u32, native: Regs, cr4: u64, config: cpuid::Config) {
    let seen = view(leaf, subleaf, native, cr4, config);
    let expected = expected(leaf, subleaf, native, cr4, config);
    assert_eq!(seen, expected, "{leaf:#x}.{subleaf:#x}");
}

/// Checks the CR0 and CR4 that the root runs with for the CR0 and CR4 that it loads, and the CR4
/// that it reads back.
fn check_cr(cr0: u64, cr4: u64) {
    assert_eq!(actual_cr0(cr0), cr0 | CR0_NE);
    let actual = actual_cr4(cr4, CR4_VMXE);
    assert_eq!(actual, (cr4 & !CR4_OWNED) | CR4_VMXE);
    assert_eq!(visible_cr4(actual), cr4 & !CR4_OWNED);
}

/// Checks hv's decision on an exit of `instruction`.
fn check_instruction(instruction: Instruction) {
    let (exit, effect) = match instruction {
        Instruction::Getsec => (Exit::Getsec, Effect::Ud),
        Instruction::Vmx => (Exit::Vmx, Effect::Ud),
        Instruction::Invd => (Exit::Invd, Effect::Wbinvd),
        Instruction::Hlt => (Exit::Hlt, Effect::Halt),
        Instruction::Monitor => (Exit::Monitor, Effect::Ud),
        Instruction::Mwait => (Exit::Mwait, Effect::Ud),
        Instruction::TripleFault => (Exit::TripleFault, Effect::Reset),
    };
    assert_eq!(decide(exit), effect);
}

/// Checks the root's XSETBV of `value` to the XCR that `ecx` names, on a CPU whose own XCR0 states
/// are `native`: hv loads XCR0 with the value if the SDM allows it of the states that the root's
/// CPUID view reports (Vol. 1, 13.3), and raises #GP otherwise.
fn check_xsetbv(ecx: u32, value: u64, native: u64, config: cpuid::Config) {
    let native = Regs {
        eax: native as u32,
        ebx: 0,
        ecx: 0,
        edx: (native >> 32) as u32,
    };
    let reported = expected(0xd, 0, native, 0, config);
    let supported = (u64::from(reported.edx) << 32) | u64::from(reported.eax);
    let bit = |n: u32| value & (1 << n) != 0;
    let avx512 = (value >> 5) & 0x7;
    // XCR0 only, with x87; AVX only with SSE; MPX's two states together; AVX-512's three together,
    // and only with AVX; AMX's two together.
    let allowed = ecx == 0
        && value & !supported == 0
        && bit(0)
        && (bit(1) || !bit(2))
        && bit(3) == bit(4)
        && (avx512 == 0 || (avx512 == 0x7 && bit(2) && bit(1)))
        && bit(17) == bit(18);
    let effect = if allowed {
        Effect::SetXcr0(value)
    } else {
        Effect::Gp
    };
    let answer = exits::xsetbv(ecx, value, supported);
    assert_eq!(
        answer, effect,
        "XSETBV {ecx:#x} {value:#x} of {supported:#x}"
    );
}
