// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's MSR policy (docs/architecture/root-partition.md): what hv does when the root reads
//! or writes an MSR. One table per vendor lists the MSRs that the root accesses natively and the
//! ones that hv intercepts, by handler. Every other MSR is denied with #GP, as if the CPU didn't
//! implement it, so that an MSR that hv doesn't know can't reach past it, and the other vendor's
//! MSRs are denied too. IA32_SPEC_CTRL's row follows the policy's `Config`: native where hv
//! switches the register, and denied elsewhere. So does the x2APIC TPR's on AMD's processors: its
//! writes are native, or hv makes them for the root where another hypervisor's nested SVM may not
//! complete them. The backend builds its MSR filter (VMX: the MSR bitmap; SVM: the MSR permissions
//! map) from `exits`; MSRs outside the filter's ranges exit anyway, to the same handlers.

use vstd::prelude::*;

use Kind::{
    ApicBase, ArchCapabilities, CoreCapabilities, DebugCtl, DebugCtlBtf, Dropped, FeatureControl,
    Forward, Gp, Icr, MicrocodeUpdate, MiscEnable, Mtrr, Native, PerfEvtSel, SpecCtrl, Tpr,
    XapicDisableStatus, Xss,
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
    /// and without the MSRs that the root can't use. AMD's processors have no such MSR, so there
    /// the root reads XAPIC_DISABLE alone, as KVM gives AMD guests: the root's x2APIC is locked
    /// under SVM as under VMX (virt-arch, 2026-12-05).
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
    /// IA32_DEBUGCTL writes: only the bits of `DEBUGCTL_ALLOWED` that every CPU takes, into the
    /// guest's IA32_DEBUGCTL.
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
    /// x2APIC TPR writes on AMD: `Forward` where `Config::forward_tpr` says so, under another
    /// hypervisor but KVM, whose nested SVM may never complete the root's own write, as WHPX's
    /// doesn't, and native elsewhere. Only AMD's table names it: `kind` resolves it.
    Tpr,
    /// AMD's MSRs that the root may use, which hv reads or writes for it on the same CPU, since the
    /// MSR permissions map can't let them run natively (C001_0000H to C001_1FFFH) or doesn't cover
    /// them (the SMCA banks), and the x2APIC TPR's writes where `Tpr` resolves so: a #GP from the
    /// CPU goes to the root. No MSR that hv owns has a forwarded write.
    Forward,
    /// Writes that complete and change nothing: AMD's MSRs that hv owns or seals, which Linux
    /// writes without checking for #GP.
    Dropped,
    /// IA32_DEBUGCTL writes on AMD: BTF only, into the guest's IA32_DEBUGCTL, since no control
    /// block of hv's virtualizes the LBR records.
    DebugCtlBtf,
    /// Writes to AMD's event selects: forwarded, except those that set HostOnly (bit 41), which
    /// would count hv's execution alone. Their reads are `Forward`.
    PerfEvtSel,
}

/// A processor's vendor, whose MSR table the root's policy follows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Vendor {
    Intel,
    Amd,
}

/// What the root's MSR policy depends on, besides the MSR: the vendor; whether hv switches
/// IA32_SPEC_CTRL at every entry and exit (`spec_ctrl`), which it does wherever the CPUs have the
/// register; whether hv makes the root's x2APIC TPR writes where the vendor's table lets it, on
/// AMD's processors (`forward_tpr`), which it does under another hypervisor but KVM; and the
/// IA32_DEBUGCTL bits that every CPU that runs guests takes (`debugctl`), which bound the ones that
/// the root may set on Intel's processors (`DEBUGCTL_ALLOWED`). They stay the same for hv's
/// lifetime, so hv builds the root's MSR filter from them once.
#[derive(Clone, Copy, Debug)]
pub struct Config {
    pub spec_ctrl: bool,
    pub forward_tpr: bool,
    pub vendor: Vendor,
    pub debugctl: u64,
}

/// Intel's processors' MSRs that the table lists, as ranges `first..=last` in increasing order,
/// with what hv does with reads and writes.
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
    // TME, with the range of memory that it leaves unencrypted (read-only to the root), IA32_XSS,
    // LBR records, and the microarchitectural controls.
    (0x981, 0x984, Native, Gp),
    (0xda0, 0xda0, Native, Xss),
    (0xdc0, 0xddf, Native, Native),
    (0x1b01, 0x1b01, Native, Native),
    // EFER, the SYSCALL MSRs, the segment bases, and TSC_AUX.
    (0xc000_0080, 0xc000_0084, Native, Native),
    (0xc000_0100, 0xc000_0103, Native, Native),
];

/// AMD's processors' MSRs that the table lists, in the same form (the AMD64 APM, Vol. 2, Table
/// A-1, and AMD's PPRs). Writes to the MSRs that hv owns or seals are dropped or raise #GP; hv's
/// configuration MSRs (DE_CFG, DE_CFG2, BP_CFG, and FP_CFG) aren't listed.
pub const AMD: [(u32, u32, Kind, Kind); 56] = [
// The TSC, the APIC base, the speculation controls, and the microcode revision.

    (0x10, 0x10, Native, Native),
    (0x1b, 0x1b, Native, ApicBase),
    (0x48, 0x48, SpecCtrl, SpecCtrl),
    (0x49, 0x49, Native, Native),
    (0x8b, 0x8b, Native, Native),
    (0xbd, 0xbd, XapicDisableStatus, Gp),
    // MPERF and APERF, the MTRRs' capabilities, IA32_ARCH_CAPABILITIES, and L1D flushes.
    (0xe7, 0xe8, Native, Native),
    (0xfe, 0xfe, Mtrr, Gp),
    (0x10a, 0x10a, ArchCapabilities, Gp),
    (0x10b, 0x10b, Native, Native),
    // SYSENTER, the machine-check globals, and IA32_DEBUGCTL.
    (0x174, 0x176, Native, Native),
    (0x179, 0x17b, Native, Native),
    (0x1d9, 0x1d9, Native, DebugCtlBtf),
    // The MTRRs, the PAT, and the machine-check banks.
    (0x200, 0x21f, Mtrr, Mtrr),
    (0x250, 0x250, Mtrr, Mtrr),
    (0x258, 0x259, Mtrr, Mtrr),
    (0x268, 0x26f, Mtrr, Mtrr),
    (0x277, 0x277, Native, Native),
    (0x2ff, 0x2ff, Mtrr, Mtrr),
    (0x400, 0x47f, Native, Native),
    // The x2APIC, whose ICR hv intercepts, and whose TPR's writes it makes where `forward_tpr`
    // says so, and IA32_XSS.
    (0x800, 0x807, Native, Native),
    (0x808, 0x808, Native, Tpr),
    (0x809, 0x82f, Native, Native),
    (0x830, 0x830, Native, Icr),
    (0x831, 0x8ff, Native, Native),
    (0xda0, 0xda0, Native, Xss),
    // EFER, the SYSCALL MSRs, the read-only MPERF and APERF, the segment bases, and TSC_AUX.
    (0xc000_0080, 0xc000_0084, Native, Native),
    (0xc000_00e7, 0xc000_00e8, Native, Native),
    (0xc000_0100, 0xc000_0103, Native, Native),
    // PerfMonV2's global control and status, the deferred-error interrupt, and the SMCA banks.
    (0xc000_0300, 0xc000_0303, Native, Native),
    (0xc000_0410, 0xc000_0410, Native, Native),
    (0xc000_2000, 0xc000_23ff, Forward, Forward),
    // The legacy event selects and counters.
    (0xc001_0000, 0xc001_0003, Forward, PerfEvtSel),
    (0xc001_0004, 0xc001_0007, Forward, Forward),
    // SYSCFG, HWCR, TOP_MEM, TOP_MEM2, NB_CFG, and the microcode loader, which hv owns or seals.
    (0xc001_0010, 0xc001_0010, Forward, Dropped),
    (0xc001_0015, 0xc001_0015, Forward, Dropped),
    (0xc001_001a, 0xc001_001a, Forward, Gp),
    (0xc001_001d, 0xc001_001d, Forward, Gp),
    (0xc001_001f, 0xc001_001f, Forward, Dropped),
    (0xc001_0020, 0xc001_0020, Gp, Dropped),
    // The P-states: their limit, control, and status, and their definitions.
    (0xc001_0061, 0xc001_0063, Forward, Forward),
    (0xc001_0064, 0xc001_006b, Forward, Gp),
    // The core event selects (even) and counters (odd).
    (0xc001_0200, 0xc001_0200, Forward, PerfEvtSel),
    (0xc001_0201, 0xc001_0201, Forward, Forward),
    (0xc001_0202, 0xc001_0202, Forward, PerfEvtSel),
    (0xc001_0203, 0xc001_0203, Forward, Forward),
    (0xc001_0204, 0xc001_0204, Forward, PerfEvtSel),
    (0xc001_0205, 0xc001_0205, Forward, Forward),
    (0xc001_0206, 0xc001_0206, Forward, PerfEvtSel),
    (0xc001_0207, 0xc001_0207, Forward, Forward),
    (0xc001_0208, 0xc001_0208, Forward, PerfEvtSel),
    (0xc001_0209, 0xc001_0209, Forward, Forward),
    (0xc001_020a, 0xc001_020a, Forward, PerfEvtSel),
    (0xc001_020b, 0xc001_020b, Forward, Forward),
    // RAPL's unit and energy counters, which are read-only, and CPPC.
    (0xc001_0299, 0xc001_029b, Forward, Gp),
    (0xc001_02b0, 0xc001_02b5, Forward, Forward),
];

/// What table `t`, which is sorted, says about the root's read (or write, if `write`) of MSR
/// `msr`.
fn lookup<const N: usize>(t: &[(u32, u32, Kind, Kind); N], msr: u32, write: bool) -> (k: Kind)
    requires
        spec::sorted(t@),
    ensures
        k == spec::lookup(t@, msr, write),
{
    proof {
        assert(t@.skip(0) =~= t@);
    }
    let mut i = 0;
    while i < t.len()
        invariant
            i <= t@.len(),
            t@.len() == N,
            spec::sorted(t@.skip(i as int)),
            spec::lookup(t@.skip(i as int), msr, write) == spec::lookup(t@, msr, write),
        decreases t@.len() - i,
    {
        let (first, last, read, written) = t[i];
        proof {
            assert(t@.skip(i as int)[0] == t@[i as int]);
        }
        if msr < first {
            proof {
                proofs::lemma_below(t@.skip(i as int), msr, write);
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
            assert(t@.skip(i as int + 1) =~= t@.skip(i as int).drop_first());
        }
        i += 1;
    }
    proof {
        assert(t@.skip(i as int).len() == 0);
    }
    Gp
}

/// What vendor `vendor`'s table says about the root's read (or write, if `write`) of MSR `msr`.
fn table(msr: u32, write: bool, vendor: Vendor) -> (k: Kind)
    ensures
        k == spec::vendor_table(msr, write, vendor),
{
    proof {
        proofs::lemma_table_sorted();
        proofs::lemma_amd_sorted();
    }
    match vendor {
        Vendor::Intel => lookup(&TABLE, msr, write),
        Vendor::Amd => lookup(&AMD, msr, write),
    }
}

/// What hv does with the root's read (or write, if `write`) of MSR `msr`, under `config`.
pub fn kind(msr: u32, write: bool, config: &Config) -> (k: Kind)
    ensures
        k == spec::kind(msr, write, *config),
{
    match table(msr, write, config.vendor) {
        SpecCtrl => if config.spec_ctrl {
            Native
        } else {
            Gp
        },
        Tpr => if config.forward_tpr {
            Forward
        } else {
            Native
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
/// the microcode staging MSRs), MCU_EXTENDED_SERVICE (bit 22, IA32_MCU_EXT_SERVICE),
/// OVERCLOCKING_STATUS (bit 23, IA32_OVERCLOCKING_STATUS), and PBOPT_SUPPORT (bit 32,
/// IA32_PBOPT_CTRL). Bit 63 enumerates MSRs too, from 5000_0000H on, by which a hypervisor and its
/// guest agree on mitigations: only a hypervisor below hv would set it.
pub const ARCH_CAPABILITIES_HIDDEN: u64 = 0x8000_0001_00c1_0e00;

/// The IA32_CORE_CAPABILITIES bits that enumerate MSRs that the root can't use, so that it doesn't
/// see them: STLB_QOS (bit 0, the MSRs from 1A8FH on), Remote Action Requests (bit 1),
/// INTEGRITY_CAPABILITIES (bit 2, IA32_INTEGRITY_CAPABILITIES and the in-field scan MSRs), and
/// SNOOP_FILTER_QOS (bit 6, its masks). Intel's white paper 341431 names bit 1, which the SDM leaves
/// reserved. Its MSRs, EDH to F0H, hold physical addresses that the processor reads and writes.
pub const CORE_CAPABILITIES_HIDDEN: u64 = 0x47;

/// The IA32_MISC_ENABLE bits that the root can't change, since hv depends on them too: ENABLE
/// MONITOR FSM (bit 18) and Limit CPUID Maxval (bit 22), which change the CPUID results that hv
/// reads, and XD Bit Disable (bit 34), which would make hv's execute-disable page-table bits
/// reserved.
pub const MISC_ENABLE_FIXED: u64 = 0x4_0044_0000;

/// IA32_XAPIC_DISABLE_STATUS[0], LEGACY_XAPIC_DISABLED: the x2APIC is locked.
pub const LEGACY_XAPIC_DISABLED: u64 = 1;

/// IA32_APIC_BASE[8]: the processor is the BSP.
pub const APIC_BASE_BSP: u64 = 1 << 8;

/// The IA32_DEBUGCTL bits that the root may set, where every CPU that runs guests takes them
/// (`Config::debugctl`): LBR (bit 0), BTF (bit 1), FREEZE_LBRS_ON_PMI (bit 11), which stops the
/// last-branch records when a performance counter overflows, and FREEZE_WHILE_SMM (bit 14), which
/// stops the performance counters in SMM.
pub const DEBUGCTL_ALLOWED: u64 = 0x4803;

/// IA32_DEBUGCTL's BTF (bit 1): the only bit that the root may set on AMD.
pub const DEBUGCTL_BTF: u64 = 0x2;

/// An AMD event select's HostOnly (bit 41): count only while the processor runs the host, hv.
pub const HOST_ONLY: u64 = 1 << 41;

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
    /// WRMSR completes, then hv writes this value to the guest's IA32_DEBUGCTL.
    DebugCtl(u64),
    /// WRMSR completes once hv writes this value to the MSR. If the CPU refuses that write with
    /// #GP, as for a bit that it doesn't let software change, the root gets the #GP.
    WriteMsr(u64),
    /// RDMSR returns the MSR's value, which hv reads on the same CPU. If the CPU refuses the read
    /// with #GP, the root gets the #GP.
    ReadMsr,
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
        (DebugCtl, Some(v)) if v & !(DEBUGCTL_ALLOWED & config.debugctl) == 0 => Outcome::DebugCtl(
            v,
        ),
        (DebugCtlBtf, Some(v)) if v & !DEBUGCTL_BTF == 0 => Outcome::DebugCtl(v),
        (MiscEnable, Some(v)) if ((env.misc_enable ^ v) & MISC_ENABLE_FIXED)
            == 0 => Outcome::WriteMsr(v),
        (Xss, Some(v)) if matches!(env.xss, Some(states) if v & !states == 0) => Outcome::WriteMsr(
            v,
        ),
        (Forward, None) => Outcome::ReadMsr,
        (Forward, Some(v)) => Outcome::WriteMsr(v),
        (PerfEvtSel, Some(v)) if v & HOST_ONLY == 0 => Outcome::WriteMsr(v),
        (Dropped, Some(_)) => Outcome::Done,
        (Mtrr, _) => Outcome::Mtrr,
        (Icr, _) => Outcome::Icr,
        _ => Outcome::Gp,
    }
}

} // verus!
