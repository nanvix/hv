// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `root` target: hv-partition's root policies (`hv_partition::root`), on what the root does
//! and what its CPU reports. A run checks what the root may see and do, as
//! docs/architecture/root-partition.md states it, apart from the policies' own specifications:
//! - CPUID: the root never sees VMX, SMX, the hypervisor bit, or the other features that hv hides
//!   (the masks of `cpuid`; INVPCID, WAITPKG, RDPID, and RDTSCP unless the backend enables them;
//!   and MONITOR where its exits are forced); the hypervisor range, the hidden features' own
//!   leaves, and the hidden XSAVE states' subleaves read as zero; XCR0's and IA32_XSS's states
//!   are among the allowlisted ones; OSXSAVE and OSPKE follow the root's CR4; and the topology
//!   leaves count the root's processors, as configured;
//! - CR0 and CR4: the root runs with its own CR0 with NE set, and with its CR4 with VMXE set and
//!   SMXE, UINTR, and FRED clear, and reads back the CR4 that it loaded, but for the bits that hv
//!   owns, which it reads as clear;
//! - GETSEC, the VMX instructions, MONITOR, and MWAIT raise #UD, INVD runs as WBINVD, HLT halts
//!   the root's vCPU, and a triple fault resets the platform;
//! - XSETBV loads only XCR0, with x87, and with states that the root's CPUID view reports.

use arbitrary::Arbitrary;
use hv_partition::root::cpuid::{self, *};
use hv_partition::root::cr::{CR0_NE, CR4_OWNED, CR4_VMXE, actual_cr0, actual_cr4, visible_cr4};
use hv_partition::root::exits::{self, Effect, Exit, decide};

mod seeds;
#[cfg(test)]
mod tests;

pub use seeds::seeds;

/// The leaves of the features that hv hides, which read as zero: DCA's, RDT's, SGX's, Processor
/// Trace's, PCONFIG's, the architectural LBRs', and HRESET's.
const HIDDEN_LEAVES: [u32; 8] = [0x9, 0xf, 0x10, 0x12, 0x14, 0x1b, 0x1c, 0x20];

/// A run: what the root does, in order.
#[derive(Arbitrary, Debug, Clone, PartialEq)]
pub struct Input {
    accesses: Vec<Access>,
}

/// One thing that the root does.
#[derive(Arbitrary, Debug, Clone, PartialEq)]
enum Access {
    /// CPUID leaf `leaf`, subleaf `subleaf`, on a CPU whose own results are `native`, while the
    /// root's CR4 is `cr4`.
    Cpuid {
        config: Config,
        leaf: Leaf,
        subleaf: u8,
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
}

/// What the root's CPUID view depends on besides the CPU's results (`cpuid::Config`).
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
struct Config {
    hide_monitor: bool,
    rdtscp: bool,
    invpcid: bool,
    xsaves: bool,
    user_wait: bool,
    topology: [u16; 6],
}

impl Config {
    fn cpuid(self) -> cpuid::Config {
        cpuid::Config {
            hide_monitor: self.hide_monitor,
            rdtscp: self.rdtscp,
            invpcid: self.invpcid,
            xsaves: self.xsaves,
            user_wait: self.user_wait,
            topology: self.topology,
        }
    }
}

/// A CPUID leaf.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
enum Leaf {
    /// One of the basic leaves, up to 20H.
    Basic(u8),
    /// One of the first leaves of the hypervisor range, at 4000_0000H.
    Hypervisor(u8),
    /// One of the first extended leaves, at 8000_0000H.
    Extended(u8),
    Any(u32),
}

impl Leaf {
    fn value(self) -> u32 {
        match self {
            Leaf::Basic(n) => u32::from(n % 0x21),
            Leaf::Hypervisor(n) => 0x4000_0000 | u32::from(n),
            Leaf::Extended(n) => 0x8000_0000 | u32::from(n % 9),
            Leaf::Any(leaf) => leaf,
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
                check_cpuid(
                    leaf.value(),
                    u32::from(subleaf),
                    native,
                    cr4,
                    config.cpuid(),
                );
            }
            Access::Cr { cr0, cr4 } => check_cr(cr0, cr4),
            Access::Instruction(instruction) => check_instruction(instruction),
            Access::Xsetbv {
                config,
                ecx,
                value,
                native,
            } => check_xsetbv(ecx, value, native, config.cpuid()),
        }
    }
}

/// The bit `bit` unless `enabled`.
fn unless(enabled: bool, bit: u32) -> u32 {
    if enabled { 0 } else { bit }
}

/// Checks the root's view of CPUID leaf `leaf`, subleaf `subleaf`, on a CPU whose own results are
/// `native`, while its CR4 is `cr4`.
fn check_cpuid(leaf: u32, subleaf: u32, native: Regs, cr4: u64, config: cpuid::Config) {
    let r = view(leaf, subleaf, native, cr4, config);
    let zeros = Regs {
        eax: 0,
        ebx: 0,
        ecx: 0,
        edx: 0,
    };
    let monitor = leaf == 5 && config.hide_monitor;
    if leaf >> 28 == 4 || HIDDEN_LEAVES.contains(&leaf) || monitor {
        assert_eq!(r, zeros);
        return;
    }
    match (leaf, subleaf) {
        (1, _) => {
            let hidden = LEAF1_ECX_HIDDEN | if config.hide_monitor { MONITOR } else { 0 };
            assert_eq!(r.ecx & hidden, 0);
            assert_eq!(r.ecx & OSXSAVE != 0, cr4 & CR4_OSXSAVE != 0);
            assert_eq!(r.edx & DS, 0);
        }
        (6, _) => {
            assert_eq!(r.eax & LEAF6_EAX_HIDDEN, 0);
            assert_eq!(r.ecx & THREAD_DIRECTOR_CLASSES, 0);
            assert_eq!(r.edx, 0);
        }
        (7, 0) => {
            let ebx = LEAF7_EBX_HIDDEN | unless(config.invpcid, INVPCID);
            let ecx =
                LEAF7_ECX_HIDDEN | unless(config.user_wait, WAITPKG) | unless(config.rdtscp, RDPID);
            assert_eq!(r.ebx & ebx, 0);
            assert_eq!(r.ecx & ecx, 0);
            assert_eq!(r.ecx & OSPKE != 0, cr4 & CR4_PKE != 0);
            assert_eq!(r.edx & LEAF7_EDX_HIDDEN, 0);
            assert_ne!(r.edx & ARCH_CAPABILITIES, 0);
        }
        (7, 1) => {
            assert_eq!(r.eax & LEAF7_1_EAX_HIDDEN, 0);
            assert_eq!((r.ebx & PPIN, r.ecx & MSR_IMM, r.edx & APX), (0, 0, 0));
        }
        (0xd, 0) => {
            assert_eq!(r.eax & !XCR0_VISIBLE, 0);
            assert_eq!(r.edx, 0);
        }
        (0xd, 1) => {
            assert_eq!(r.edx, 0);
            if config.xsaves {
                assert_eq!(r.ecx & !XSS_VISIBLE, 0);
            } else {
                assert_eq!((r.eax & XSAVES, r.ecx), (0, 0));
            }
        }
        (0xd, state) => {
            // A state's subleaf reads as zero unless the root may enable the state.
            let visible = XCR0_VISIBLE | if config.xsaves { XSS_VISIBLE } else { 0 };
            if state >= 32 || visible & (1 << state) == 0 {
                assert_eq!(r, zeros);
            }
        }
        (0x19, _) => assert_eq!(r.ebx & IWKEY_BACKUP, 0),
        (0xb | 0x1f, _) => {
            // The level type's count of the root's processors, if configured.
            let level = (native.ecx >> 8) & 0xff;
            let count = config.topology.get((level as usize).wrapping_sub(1));
            if let Some(&count) = count
                && count != 0
            {
                assert_eq!(r.ebx & 0xffff, u32::from(count));
            }
        }
        (0x8000_0001, _) => assert_eq!(r.edx & unless(config.rdtscp, RDTSCP), 0),
        _ => {}
    }
}

/// Checks the CR0 and CR4 that the root runs with for the CR0 and CR4 that it loads, and the CR4
/// that it reads back.
fn check_cr(cr0: u64, cr4: u64) {
    assert_eq!(actual_cr0(cr0), cr0 | CR0_NE);
    let actual = actual_cr4(cr4);
    assert_eq!(actual & CR4_OWNED, CR4_VMXE);
    assert_eq!(actual & !CR4_OWNED, cr4 & !CR4_OWNED);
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

/// Checks the root's XSETBV of `value` to the XCR that `ecx` names, against the XCR0 states that
/// its CPUID view reports on a CPU whose own are `native`.
fn check_xsetbv(ecx: u32, value: u64, native: u64, config: cpuid::Config) {
    let native = Regs {
        eax: native as u32,
        ebx: 0,
        ecx: 0,
        edx: (native >> 32) as u32,
    };
    let reported = view(0xd, 0, native, 0, config);
    let supported = (u64::from(reported.edx) << 32) | u64::from(reported.eax);
    match exits::xsetbv(ecx, value, supported) {
        Effect::Gp => {}
        Effect::SetXcr0(xcr0) => {
            assert_eq!((ecx, xcr0), (0, value));
            assert_ne!(xcr0 & 1, 0);
            assert_eq!(xcr0 & !supported, 0);
            assert_eq!(xcr0 & !u64::from(XCR0_VISIBLE), 0);
        }
        effect => panic!("XSETBV can only raise #GP or load XCR0, not {effect:?}"),
    }
}
