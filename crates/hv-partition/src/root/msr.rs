// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's MSR policy (docs/architecture/root-partition.md): what hv does when the root reads
//! or writes an MSR. One table lists the MSRs that the root accesses natively and the ones that hv
//! intercepts, by handler. Every other MSR is denied with #GP, as if the CPU didn't implement it,
//! so that an MSR that hv doesn't know can't reach past it. IA32_SPEC_CTRL's row follows the
//! policy's `Config`: native where hv switches the register, and denied elsewhere. The backend
//! builds its MSR filter (VMX: the MSR bitmap) from `exits`; MSRs outside the filter's ranges exit
//! anyway, to the same handlers.

use vstd::prelude::*;

use Kind::{
    ApicBase, ArchCapabilities, CoreCapabilities, DebugCtl, FeatureControl, Gp, Icr,
    MicrocodeUpdate, MiscEnable, Mtrr, Native, SpecCtrl, XapicDisableStatus, Xss,
};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// What hv does with an access of the root to an MSR.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// The root accesses the MSR natively: the access doesn't exit.
    Native,
    /// #GP: the MSR is hidden, or not allowed to the root, or read-only.
    Gp,
    /// IA32_FEATURE_CONTROL reads: locked, without the VMX, SENTER, and SGX enables.
    FeatureControl,
    /// IA32_ARCH_CAPABILITIES reads: the CPU's value, with IA32_XAPIC_DISABLE_STATUS enumerated,
    /// and without the MSRs that the root can't use.
    ArchCapabilities,
    /// IA32_CORE_CAPABILITIES reads: the CPU's value, without the MSRs that the root can't use.
    CoreCapabilities,
    /// IA32_XAPIC_DISABLE_STATUS reads: the legacy xAPIC mode is disabled.
    XapicDisableStatus,
    /// IA32_APIC_BASE writes: the x2APIC is locked and the APIC doesn't move, so only writes that
    /// keep the value are accepted.
    ApicBase,
    /// IA32_BIOS_UPDT_TRIG writes: dropped, so that microcode loads fail.
    MicrocodeUpdate,
    /// IA32_DEBUGCTL writes: LBR and BTF only, into the guest's IA32_DEBUGCTL.
    DebugCtl,
    /// IA32_MISC_ENABLE writes: written by hv, if they keep the bits that hv depends on. Reads stay
    /// native.
    MiscEnable,
    /// IA32_XSS writes: the states that the root's CPUID reports only, written by hv. Reads stay
    /// native.
    Xss,
    /// The MTRRs: the root's shadow MTRRs.
    Mtrr,
    /// x2APIC ICR writes: hv's INIT and SIPI emulation.
    Icr,
    /// IA32_SPEC_CTRL: native where hv switches it at every entry and exit, and #GP elsewhere, as
    /// CPUID implies, so that the root's value never stays in a register that hv doesn't switch
    /// (`Config::spec_ctrl`). Only the table names it: `kind` resolves it.
    SpecCtrl,
}

/// What the root's MSR filter depends on, besides the MSR: whether hv switches IA32_SPEC_CTRL at
/// every entry and exit (`spec_ctrl`), which it does wherever the CPUs have the register. It stays
/// the same for hv's lifetime, so hv builds the filter from it once.
#[derive(Clone, Copy, Debug)]
pub struct Config {
    pub spec_ctrl: bool,
}

/// The MSRs that the table lists, as ranges `first..=last` in increasing order, with what hv does
/// with reads and writes.
pub const TABLE: [(u32, u32, Kind, Kind); 72] = [
// The TSC, the platform ID, and the APIC base.

    (0x10, 0x10, Native, Native),
    (0x17, 0x17, Native, Native),
    (0x1b, 0x1b, Native, ApicBase),
    // Split-lock detection, the SMI and thread counts, feature control, and the TSC adjustment.
    (0x33, 0x35, Native, Native),
    (0x3a, 0x3a, FeatureControl, Gp),
    (0x3b, 0x3b, Native, Native),
    // Speculation controls, microcode loads, and the microcode revision.
    (0x48, 0x48, SpecCtrl, SpecCtrl),
    (0x49, 0x49, Native, Native),
    (0x79, 0x79, Native, MicrocodeUpdate),
    (0x8b, 0x8b, Native, Native),
    (0xbd, 0xbd, XapicDisableStatus, Gp),
    // Performance counters, platform information, core capabilities, UMWAIT and package C-state
    // control, and the APERF and MPERF counters.
    (0xc1, 0xc8, Native, Native),
    (0xce, 0xce, Native, Native),
    (0xcf, 0xcf, CoreCapabilities, Gp),
    (0xe1, 0xe2, Native, Native),
    (0xe7, 0xe8, Native, Native),
    (0xfe, 0xfe, Mtrr, Gp),
    // IA32_ARCH_CAPABILITIES, L1D flushes, the TSX and microcode option controls, and CPUID
    // faulting.
    (0x10a, 0x10a, ArchCapabilities, Gp),
    (0x10b, 0x10b, Native, Native),
    (0x122, 0x123, Native, Native),
    (0x140, 0x140, Native, Native),
    // SYSENTER, machine-check globals, event selects, performance and thermal control, and the
    // miscellaneous enables.
    (0x174, 0x176, Native, Native),
    (0x179, 0x17b, Native, Native),
    (0x186, 0x18d, Native, Native),
    (0x198, 0x19c, Native, Native),
    (0x1a0, 0x1a0, Native, MiscEnable),
    (0x1a2, 0x1a2, Native, Native),
    (0x1a4, 0x1a4, Native, Native),
    (0x1a6, 0x1a7, Native, Native),
    (0x1ad, 0x1af, Native, Native),
    (0x1b0, 0x1b2, Native, Native),
    // XFD, the LBR controls, IA32_DEBUGCTL, the last-exception records, and power control.
    (0x1c4, 0x1c5, Native, Native),
    (0x1c8, 0x1c9, Native, Native),
    (0x1d9, 0x1d9, Native, DebugCtl),
    (0x1dd, 0x1de, Native, Native),
    (0x1fc, 0x1fc, Native, Native),
    // The variable and fixed MTRRs, the PAT, machine-check controls, and the default MTRR type.
    (0x200, 0x21f, Mtrr, Mtrr),
    (0x250, 0x250, Mtrr, Mtrr),
    (0x258, 0x259, Mtrr, Mtrr),
    (0x268, 0x26f, Mtrr, Mtrr),
    (0x277, 0x277, Native, Native),
    (0x280, 0x29f, Native, Native),
    (0x2ff, 0x2ff, Mtrr, Mtrr),
    // Fixed and global performance counters, top-down metrics, C-state residencies, and
    // machine-check banks.
    (0x309, 0x30c, Native, Native),
    (0x329, 0x329, Native, Native),
    (0x345, 0x345, Native, Native),
    (0x38d, 0x392, Native, Native),
    (0x3f8, 0x3fe, Native, Native),
    (0x400, 0x47f, Native, Native),
    (0x4c1, 0x4c8, Native, Native),
    (0x4d0, 0x4d0, Native, Native),
    // RAPL, package C-state residencies, power-plane and TDP controls, and LBR records.
    (0x606, 0x606, Native, Native),
    (0x60d, 0x60d, Native, Native),
    (0x610, 0x61d, Native, Native),
    (0x630, 0x632, Native, Native),
    (0x638, 0x642, Native, Native),
    (0x648, 0x64f, Native, Native),
    (0x680, 0x69f, Native, Native),
    // CET, performance-limit reasons, LBR records, the TSC deadline, PKRS, and HWP.
    (0x6a0, 0x6a8, Native, Native),
    (0x6b0, 0x6b1, Native, Native),
    (0x6c0, 0x6df, Native, Native),
    (0x6e0, 0x6e1, Native, Native),
    (0x770, 0x777, Native, Native),
    // The x2APIC, whose ICR hv intercepts.
    (0x800, 0x82f, Native, Native),
    (0x830, 0x830, Native, Icr),
    (0x831, 0x8ff, Native, Native),
    // TME (read-only to the root), IA32_XSS, LBR records, and the microarchitectural controls.
    (0x981, 0x982, Native, Gp),
    (0xda0, 0xda0, Native, Xss),
    (0xdc0, 0xddf, Native, Native),
    (0x1b01, 0x1b01, Native, Native),
    // EFER, the SYSCALL MSRs, the segment bases, and TSC_AUX.
    (0xc000_0080, 0xc000_0084, Native, Native),
    (0xc000_0100, 0xc000_0103, Native, Native),
];

/// What the table says about the root's read (or write, if `write`) of MSR `msr`.
fn table(msr: u32, write: bool) -> (k: Kind)
    ensures
        k == spec::table(msr, write),
{
    proof {
        proofs::lemma_table_sorted();
        assert(TABLE@.skip(0) =~= TABLE@);
    }
    let mut i = 0;
    while i < TABLE.len()
        invariant
            i <= TABLE.len(),
            spec::sorted(TABLE@.skip(i as int)),
            spec::lookup(TABLE@.skip(i as int), msr, write) == spec::table(msr, write),
        decreases TABLE.len() - i,
    {
        let (first, last, read, written) = TABLE[i];
        proof {
            assert(TABLE@.skip(i as int)[0] == TABLE@[i as int]);
        }
        if msr < first {
            proof {
                proofs::lemma_below(TABLE@.skip(i as int), msr, write);
            }
            return Gp;
        }
        if msr <= last {
            return if write {
                written
            } else {
                read
            };
        }
        proof {
            assert(TABLE@.skip(i as int + 1) =~= TABLE@.skip(i as int).drop_first());
        }
        i += 1;
    }
    proof {
        assert(TABLE@.skip(i as int).len() == 0);
    }
    Gp
}

/// What hv does with the root's read (or write, if `write`) of MSR `msr`, under `config`.
pub fn kind(msr: u32, write: bool, config: &Config) -> (k: Kind)
    ensures
        k == spec::kind(msr, write, *config),
{
    match table(msr, write) {
        SpecCtrl => if config.spec_ctrl {
            Native
        } else {
            Gp
        },
        k => k,
    }
}

/// Whether the root's read (or write, if `write`) of MSR `msr` exits to hv, under `config`: hv's
/// MSR filter for the root.
pub fn exits(msr: u32, write: bool, config: &Config) -> (r: bool)
    ensures
        r == spec::exits(msr, write, *config),
{
    !matches!(kind(msr, write, config), Native)
}

/// IA32_FEATURE_CONTROL: the lock (bit 0), and the bits the root never sees set: VMX inside and
/// outside SMX (bits 1 and 2), the SENTER enables (bits 15:8), and SGX's launch control and global
/// enables (bits 17 and 18).
pub const FEATURE_CONTROL_LOCK: u64 = 1;

pub const FEATURE_CONTROL_HIDDEN: u64 = 0x6_ff06;

/// IA32_ARCH_CAPABILITIES[21], XAPIC_DISABLE: IA32_XAPIC_DISABLE_STATUS is enumerated.
pub const XAPIC_DISABLE: u64 = 1 << 21;

/// The IA32_ARCH_CAPABILITIES bits that enumerate MSRs that the root can't use, so that it doesn't
/// see them: MCU_CONTROL (bit 9, IA32_MCU_CONTROL), MISC_PACKAGE_CTLS and ENERGY_FILTERING_CTL
/// (bits 10 and 11, IA32_MISC_PACKAGE_CTLS), MCU_ENUMERATION (bit 16, IA32_MCU_ENUMERATION and
/// the microcode staging MSRs), and OVERCLOCKING_STATUS (bit 23, IA32_OVERCLOCKING_STATUS).
pub const ARCH_CAPABILITIES_HIDDEN: u64 = 0x81_0e00;

/// The IA32_CORE_CAPABILITIES bit that the root doesn't see: INTEGRITY_CAPABILITIES (bit 2), which
/// enumerates IA32_INTEGRITY_CAPABILITIES and the in-field scan MSRs.
pub const CORE_CAPABILITIES_HIDDEN: u64 = 1 << 2;

/// The IA32_MISC_ENABLE bits that the root can't change, since hv depends on them too: ENABLE
/// MONITOR FSM (bit 18) and Limit CPUID Maxval (bit 22), which change the CPUID results that hv
/// reads, and XD Bit Disable (bit 34), which would make hv's execute-disable page-table bits
/// reserved.
pub const MISC_ENABLE_FIXED: u64 = 0x4_0044_0000;

/// IA32_XAPIC_DISABLE_STATUS[0], LEGACY_XAPIC_DISABLED: the x2APIC is locked.
pub const LEGACY_XAPIC_DISABLED: u64 = 1;

/// IA32_APIC_BASE[8]: the processor is the BSP.
pub const APIC_BASE_BSP: u64 = 1 << 8;

/// IA32_DEBUGCTL's LBR (bit 0) and BTF (bit 1): the bits the root may set.
pub const DEBUGCTL_ALLOWED: u64 = 0x3;

/// The CPU's values that the handlers report or check, which hv reads on each CPU at boot.
#[derive(Clone, Copy, Debug)]
pub struct Env {
    pub feature_control: u64,
    /// IA32_ARCH_CAPABILITIES, or 0 if the CPU doesn't enumerate it.
    pub arch_capabilities: u64,
    /// IA32_CORE_CAPABILITIES, or `None` if the CPU doesn't enumerate it (CPUID.(EAX=07H,ECX=0):
    /// EDX[30]).
    pub core_capabilities: Option<u64>,
    /// IA32_MISC_ENABLE as hv found it at boot: the baseline for the bits that the root can't
    /// change (`MISC_ENABLE_FIXED`), which stays the same after the root's accepted writes.
    pub misc_enable: u64,
    /// IA32_APIC_BASE, with the x2APIC enabled.
    pub apic_base: u64,
    /// The IA32_XSS states that the root's CPUID view reports (CPUID.(EAX=0DH,ECX=1):EDX:ECX), or
    /// `None` if the view doesn't report XSAVES (CPUID.(EAX=0DH,ECX=1):EAX[3]): then the root has
    /// no IA32_XSS, which the CPU may lack too.
    pub xss: Option<u64>,
}

/// What hv does with an MSR access of the root that exits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// RDMSR returns this value.
    Value(u64),
    /// WRMSR completes and changes nothing.
    Done,
    /// WRMSR completes once hv writes this value to the guest's IA32_DEBUGCTL.
    DebugCtl(u64),
    /// WRMSR completes once hv writes this value to the MSR. If the CPU refuses that write with
    /// #GP, as for a bit that it doesn't let software change, the root gets the #GP.
    WriteMsr(u64),
    /// The root's shadow MTRRs answer.
    Mtrr,
    /// hv's INIT and SIPI emulation answers.
    Icr,
    /// The access raises #GP.
    Gp,
}

/// What hv does with the root's read (`value` is `None`) or write of `value` to MSR `msr`, an
/// access that exits under `config`.
pub fn handle(msr: u32, value: Option<u64>, env: &Env, config: &Config) -> (o: Outcome)
    requires
        spec::exits(msr, value is Some, *config),
    ensures
        o == spec::handle(msr, value, *env, *config),
{
    match (kind(msr, value.is_some(), config), value) {
        (FeatureControl, _) => Outcome::Value(
            (env.feature_control & !FEATURE_CONTROL_HIDDEN) | FEATURE_CONTROL_LOCK,
        ),
        (ArchCapabilities, _) => Outcome::Value(
            (env.arch_capabilities & !ARCH_CAPABILITIES_HIDDEN) | XAPIC_DISABLE,
        ),
        (CoreCapabilities, _) => match env.core_capabilities {
            Some(v) => Outcome::Value(v & !CORE_CAPABILITIES_HIDDEN),
            None => Outcome::Gp,
        },
        (XapicDisableStatus, _) => Outcome::Value(LEGACY_XAPIC_DISABLED),
        (ApicBase, Some(v)) if (env.apic_base ^ v) & !APIC_BASE_BSP == 0 => Outcome::Done,
        (MicrocodeUpdate, _) => Outcome::Done,
        (DebugCtl, Some(v)) if v & !DEBUGCTL_ALLOWED == 0 => Outcome::DebugCtl(v),
        (MiscEnable, Some(v)) if ((env.misc_enable ^ v) & MISC_ENABLE_FIXED)
            == 0 => Outcome::WriteMsr(v),
        (Xss, Some(v)) if matches!(env.xss, Some(states) if v & !states == 0) => Outcome::WriteMsr(
            v,
        ),
        (Mtrr, _) => Outcome::Mtrr,
        (Icr, _) => Outcome::Icr,
        _ => Outcome::Gp,
    }
}

} // verus!
