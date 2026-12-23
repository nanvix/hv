// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Intel's features that work through MSRs: the root's CPUID view, and the capability MSRs that hv
//! answers for the root, show each exactly where hv's MSR table for Intel's processors serves an MSR
//! that it needs. Showing one that hv denies would raise #GP in a root that trusts what it reads,
//! and hiding one that hv serves would take it away for nothing. It's the twin of AMD's
//! (`root_amd_features`).
//!
//! The features that take bits of IA32_DEBUGCTL are left out, since hv answers its writes bit by
//! bit: bus-lock detection, and the freezes of the LBRs and the counters, at a PMI or in SMM. So are
//! two that hv hides, since Intel's manuals name their MSRs without addresses: the snoop filter's QoS
//! (IA32_CORE_CAPABILITIES bit 6), and IA32_SOC_CAPABILITIES (CPUID.(EAX=07H,ECX=1):ECX[8]).

use std::ops::RangeInclusive;

use hv_partition::root::cpuid::{Config, Regs, view};
use hv_partition::root::msr::{self, Env, Kind, Outcome, Vendor};

/// The root's MSR policy on `vendor`'s processors.
fn policy(vendor: Vendor) -> msr::Config {
    msr::Config {
        spec_ctrl: true,
        forward_tpr: false,
        vendor,
        debugctl: 0,
    }
}

/// Whether hv lets the root read (or write, if `write`) MSR `msr` on `vendor`'s processors.
fn served(msr: u32, write: bool, vendor: Vendor) -> bool {
    let kind = msr::kind(msr, write, &policy(vendor));
    !matches!(kind, Kind::Gp | Kind::Dropped)
}

/// The root's view of CPUID leaf `leaf`, subleaf `subleaf`, under VMX, on a CPU whose own results
/// are `native`, and where the backend enables every instruction.
fn seen(leaf: u32, subleaf: u32, native: Regs) -> Regs {
    let config = Config {
        hide_monitor: false,
        rdtscp: true,
        invpcid: true,
        xsaves: true,
        user_wait: true,
        hide_cet: false,
        hide_tsc_msrs: false,
        hide_rdseed: false,
        cap_addresses: false,
        topology: [0; 6],
        ext_topology: [0; 4],
    };
    view(leaf, subleaf, native, 0, config)
}

/// A CPUID bit: its leaf, its subleaf, its register (EAX to EDX as 0 to 3), and its number there.
type Feature = (u32, u32, usize, u32);

/// Whether the root's view shows `feature` on a CPU that sets every CPUID bit.
fn shown((leaf, subleaf, reg, bit): Feature) -> bool {
    let all = Regs {
        eax: !0,
        ebx: !0,
        ecx: !0,
        edx: !0,
    };
    let r = seen(leaf, subleaf, all);
    [r.eax, r.ebx, r.ecx, r.edx][reg] & (1 << bit) != 0
}

/// Features that work through MSRs (the SDM, Vol. 1, chapter 21, and Vol. 4, Table 2-2), each with
/// an MSR that it needs, and whether it needs to write it.
const MSR_FEATURES: [(Feature, u32, bool); 74] = [
    ((0x1, 0, 2, 2), 0x600, true),        // DTES64: DS_AREA
    ((0x1, 0, 2, 5), 0x480, false),       // VMX: VMX_BASIC
    ((0x1, 0, 2, 7), 0x199, true),        // EIST: PERF_CTL
    ((0x1, 0, 2, 11), 0xc80, true),       // SDBG: DEBUG_INTERFACE
    ((0x1, 0, 2, 15), 0x345, false),      // PDCM: PERF_CAPABILITIES
    ((0x1, 0, 2, 18), 0x1f8, false),      // DCA: PLATFORM_DCA_CAP
    ((0x1, 0, 2, 21), 0x808, true),       // x2APIC: the TPR
    ((0x1, 0, 2, 24), 0x6e0, true),       // TSC-deadline timer: TSC_DEADLINE
    ((0x1, 0, 3, 21), 0x3f1, true),       // DS: PEBS_ENABLE
    ((0x1, 0, 3, 22), 0x19a, true),       // ACPI: CLOCK_MODULATION
    ((0x6, 0, 0, 6), 0x1b1, false),       // PTM: PACKAGE_THERM_STATUS
    ((0x6, 0, 0, 7), 0x770, true),        // HWP: PM_ENABLE
    ((0x6, 0, 0, 8), 0x773, true),        // HWP's notifications: HWP_INTERRUPT
    ((0x6, 0, 0, 9), 0x774, true),        // HWP's activity window: HWP_REQUEST
    ((0x6, 0, 0, 10), 0x774, true),       // HWP's energy preference: HWP_REQUEST
    ((0x6, 0, 0, 11), 0x772, true),       // HWP's package requests: HWP_REQUEST_PKG
    ((0x6, 0, 0, 13), 0xdb0, true),       // HDC: PKG_HDC_CTL
    ((0x6, 0, 0, 18), 0x657, true),       // Fast HWP_REQUEST access: FAST_UNCORE_MSRS_CTL
    ((0x6, 0, 0, 19), 0x17d0, true),      // HFI: HW_FEEDBACK_PTR
    ((0x6, 0, 0, 22), 0x776, true),       // HWP's control: HWP_CTL
    ((0x6, 0, 0, 23), 0x17d4, true),      // Thread Director: HW_FEEDBACK_THREAD_CONFIG
    ((0x6, 0, 0, 25), 0x17d1, true),      // HFI's initialization table: HW_FEEDBACK_CONFIG
    ((0x6, 0, 2, 0), 0xe7, false),        // Hardware feedback: MPERF
    ((0x6, 0, 2, 3), 0x1b0, true),        // The energy bias: ENERGY_PERF_BIAS
    ((0x7, 0, 1, 1), 0x3b, true),         // TSC_ADJUST
    ((0x7, 0, 1, 2), 0x500, false),       // SGX: SGX_SVN_STATUS
    ((0x7, 0, 1, 12), 0xc8d, true),       // RDT monitoring: QM_EVTSEL
    ((0x7, 0, 1, 14), 0xd90, true),       // MPX: BNDCFGS
    ((0x7, 0, 1, 15), 0xc90, true),       // RDT allocation: L3_MASK_0
    ((0x7, 0, 1, 25), 0x570, true),       // Processor Trace: RTIT_CTL
    ((0x7, 0, 2, 5), 0xe1, true),         // WAITPKG: UMWAIT_CONTROL
    ((0x7, 0, 2, 7), 0x6a2, true),        // CET_SS: S_CET
    ((0x7, 0, 2, 13), 0x982, false),      // TME_EN: TME_ACTIVATE, which it only reads
    ((0x7, 0, 2, 13), 0x983, false),      // TME_EN: TME_EXCLUDE_MASK, likewise
    ((0x7, 0, 2, 13), 0x984, false),      // TME_EN: TME_EXCLUDE_BASE, likewise
    ((0x7, 0, 2, 22), 0xc000_0103, true), // RDPID: TSC_AUX
    ((0x7, 0, 2, 29), 0xd93, true),       // ENQCMD: PASID
    ((0x7, 0, 2, 30), 0x8c, true),        // SGX_LC: SGXLEPUBKEYHASH0
    ((0x7, 0, 2, 31), 0x6e1, true),       // PKS: PKRS
    ((0x7, 0, 3, 5), 0x988, true),        // UINTR: UINTR_MISC
    ((0x7, 0, 3, 9), 0x123, true),        // MCU_OPT_CTRL
    ((0x7, 0, 3, 13), 0x10f, true),       // RTM_FORCE_ABORT: TSX_FORCE_ABORT
    ((0x7, 0, 3, 19), 0x14ce, true),      // Architectural LBRs: LBR_CTL
    ((0x7, 0, 3, 20), 0x6a2, true),       // CET_IBT: S_CET
    ((0x7, 0, 3, 26), 0x49, true),        // IBRS_IBPB: PRED_CMD
    ((0x7, 0, 3, 27), 0x48, true),        // STIBP: SPEC_CTRL
    ((0x7, 0, 3, 28), 0x10b, true),       // L1D_FLUSH: FLUSH_CMD
    ((0x7, 0, 3, 29), 0x10a, false),      // ARCH_CAPABILITIES
    ((0x7, 0, 3, 30), 0xcf, false),       // CORE_CAPABILITIES
    ((0x7, 0, 3, 31), 0x48, true),        // SSBD: SPEC_CTRL
    ((0x7, 1, 0, 8), 0x1901, true),       // ARCH_PERFMON_EXT: PMC_GP0_CFG_A
    ((0x7, 1, 0, 17), 0x1cc, true),       // FRED: FRED_RSP0
    ((0x7, 1, 0, 22), 0x17da, true),      // HRESET: HRESET_ENABLE
    ((0x7, 1, 0, 27), 0x2f, false),       // MSRLIST: BARRIER
    ((0x7, 1, 1, 0), 0x4f, false),        // PPIN
    ((0x7, 1, 1, 1), 0x9f1, false),       // PBNDKB: TSE_CAPABILITY, and a VM-execution control
    ((0x7, 1, 2, 0), 0xc8d, true),        // RDT_M_ASYM: QM_EVTSEL
    ((0x7, 1, 2, 1), 0xc90, true),        // RDT_A_ASYM: L3_MASK_0
    ((0x7, 1, 3, 13), 0x985, true),       // Reserved, but Table 2-2 ties UINTR_RR to it
    ((0x7, 1, 3, 15), 0x1c, true),        // USER_MSR: USER_MSR_CTL
    ((0x7, 1, 3, 24), 0x2dc, false),      // SLSM: INTEGRITY_STATUS
    ((0x7, 2, 3, 0), 0x48, true),         // PSFD: SPEC_CTRL
    ((0x7, 2, 3, 1), 0x48, true),         // IPRED_CTRL: SPEC_CTRL
    ((0x7, 2, 3, 2), 0x48, true),         // RRSBA_CTRL: SPEC_CTRL
    ((0x7, 2, 3, 3), 0x48, true),         // DDPD_U: SPEC_CTRL
    ((0x7, 2, 3, 4), 0x48, true),         // BHI_CTRL: SPEC_CTRL
    ((0x7, 2, 3, 6), 0x33, true),         // UC_LOCK_DISABLE: MEMORY_CTRL
    ((0xd, 1, 0, 3), 0xda0, true),        // XSAVES: XSS
    ((0xd, 1, 0, 4), 0x1c4, true),        // XFD
    ((0x19, 0, 1, 4), 0xd91, true),       // Key Locker's backup: COPY_LOCAL_TO_PLATFORM
    ((0x23, 0, 0, 2), 0x1903, true),      // Auto counter reload: PMC_GP0_CFG_C
    ((0x23, 0, 0, 5), 0x3f4, true),       // Architectural PEBS: PEBS_BASE
    ((0x27, 0, 3, 1), 0xc8d, true),       // Asymmetric L3 monitoring: QM_EVTSEL
    ((0x28, 0, 1, 1), 0xc90, true),       // Asymmetric L3 allocation: L3_MASK_0
];

#[test]
fn the_view_shows_exactly_the_features_whose_msrs_hv_serves() {
    let wrong = MSR_FEATURES.map(|(feature, msr, write)| {
        let intel = shown(feature) != served(msr, write, Vendor::Intel);
        // The view doesn't know the vendor, so what it hides has to be of no use on AMD's either.
        let amd = !shown(feature) && served(msr, write, Vendor::Amd);
        (intel || amd).then_some((feature, msr))
    });
    let wrong: Vec<_> = wrong.into_iter().flatten().collect();
    assert!(wrong.is_empty(), "{wrong:x?}");
}

/// The bits of the capability MSRs that hv answers (the SDM, Vol. 4, Tables 2-2, 2-46, 2-52, and
/// 2-56, and Intel's white paper 341431 for RAR, and its guidance on branch history injection for bit
/// 63): the capability MSR, its bit, an MSR that the bit enumerates, and whether its feature writes
/// that MSR.
const CAPABILITIES: [(u32, u32, u32, bool); 21] = [
    (0x10a, 7, 0x122, true),   // TSX_CTRL
    (0x10a, 9, 0x1406, true),  // MCU_CONTROL
    (0x10a, 10, 0xbc, true),   // MISC_PACKAGE_CTLS
    (0x10a, 11, 0xbc, true),   // ENERGY_FILTERING_CTL: MISC_PACKAGE_CTLS
    (0x10a, 12, 0x1b01, true), // DOITM: UARCH_MISC_CTL
    (0x10a, 16, 0x7b, false),  // MCU_ENUMERATION
    (0x10a, 18, 0x123, true),  // FB_CLEAR_CTRL: MCU_OPT_CTRL
    (0x10a, 21, 0xbd, false),  // XAPIC_DISABLE_STATUS
    (0x10a, 22, 0x7a3, false), // MCU_EXTENDED_SERVICE: MCU_EXT_SERVICE
    (0x10a, 23, 0x195, false), // OVERCLOCKING_STATUS
    (0x10a, 25, 0x123, true),  // GDS_CTRL: MCU_OPT_CTRL
    (0x10a, 29, 0x123, true),  // IGN_UMONITOR_SUPPORT: MCU_OPT_CTRL
    (0x10a, 30, 0x123, true),  // MON_UMON_MITG_SUPPORT: MCU_OPT_CTRL
    (0x10a, 32, 0xbf, true),   // PBOPT_SUPPORT: PBOPT_CTRL
    (0xcf, 0, 0x1a8f, false),  // STLB_QOS: STLB_QOS_INFO
    (0xcf, 1, 0xed, true),     // RAR: RAR_CONTROL
    (0xcf, 2, 0x2d9, false),   // INTEGRITY_CAPABILITIES
    (0xcf, 4, 0x33, true),     // UC_LOCK_DISABLE: MEMORY_CTRL
    (0xcf, 5, 0x33, true),     // SPLIT_LOCK_DISABLE: MEMORY_CTRL
    (0xcf, 7, 0x33, true),     // UC_STORE_THROTTLING: MEMORY_CTRL
    // The MSRs of a hypervisor below: VIRTUAL_ENUMERATION.
    (0x10a, 63, 0x5000_0000, false),
];

#[test]
fn the_capability_msrs_enumerate_exactly_the_msrs_that_hv_serves() {
    let env = Env {
        feature_control: 0,
        arch_capabilities: !0,
        core_capabilities: Some(!0),
        misc_enable: 0,
        apic_base: 0,
        xss: None,
    };
    let wrong = CAPABILITIES.map(|(capabilities, bit, msr, write)| {
        let answer = msr::handle(capabilities, None, &env, &policy(Vendor::Intel));
        let Outcome::Value(value) = answer else {
            panic!("hv answers the root's reads of MSR {capabilities:#x}");
        };
        let shown = value & (1 << bit) != 0;
        (shown != served(msr, write, Vendor::Intel)).then_some((capabilities, bit, msr))
    });
    let wrong: Vec<_> = wrong.into_iter().flatten().collect();
    assert!(wrong.is_empty(), "{wrong:x?}");
}

/// The performance-monitoring leaves of a CPU with version 6, 10 general counters, 7 fixed ones,
/// and leaf 23H.
fn newest(leaf: u32, subleaf: u32) -> Regs {
    let (eax, ebx, ecx, edx) = match (leaf, subleaf) {
        (0xa, _) => (0x0d30_0a06, 0, 0x7f, 0x8607),
        (0x23, 1) => (0x3ff, 0x7f, 0, 0),
        _ => (0, 0, 0, 0),
    };
    Regs { eax, ebx, ecx, edx }
}

/// What `cpuid` lists of performance monitoring (the SDM, Vol. 3B, 22.2.5.2 and 22.2.9). Of leaf
/// 0AH, that's the version, the general counters, and the fixed ones, by the bitmap and by the
/// count: software may go by either, and Linux by the bitmap alone from version 5 on. Of leaf 23H,
/// it's the general and the fixed counters. The counters are bitmaps.
fn counters(cpuid: impl Fn(u32, u32) -> Regs) -> [u32; 6] {
    let (old, new) = (cpuid(0xa, 0), cpuid(0x23, 1));
    let first = |n: u32| (1 << n) - 1;
    [
        old.eax & 0xff,
        first((old.eax >> 8) & 0xff),
        old.ecx,
        first(old.edx & 0x1f),
        new.eax,
        new.ebx,
    ]
}

/// The versions of performance monitoring that add MSRs besides the counters' (the SDM, Vol. 4,
/// Table 2-2), or new ones for the counters (Vol. 3B, 22.2.6.1), with these MSRs.
const VERSION_MSRS: [(u32, RangeInclusive<u32>); 3] =
    [(2, 0x38d..=0x390), (4, 0x391..=0x392), (6, 0x1900..=0x1901)];

#[test]
fn the_view_lists_exactly_the_counters_that_hv_serves() {
    let served = |msr| served(msr, true, Vendor::Intel);
    // The counters of `all` that hv serves, by counter 0's MSRs and the distance to the next one's.
    let usable = |all: u32, first: &[u32], step: u32| {
        (0..32)
            .map(|n| (n, 1 << n))
            .filter(|&(n, bit)| all & bit != 0 && first.iter().all(|msr| served(msr + step * n)))
            .fold(0, |usable, (_, bit)| usable | bit)
    };
    let refused = VERSION_MSRS
        .into_iter()
        .find(|(_, msrs)| !msrs.clone().all(served));
    let [version, general, fixed, first_fixed, new_general, new_fixed] = counters(newest);
    assert_eq!(
        counters(|leaf, subleaf| seen(leaf, subleaf, newest(leaf, subleaf))),
        [
            refused.map_or(version, |(version, _)| version - 1),
            // IA32_PMCn, IA32_PERFEVTSELn, and IA32_A_PMCn; and IA32_FIXED_CTRn.
            usable(general, &[0xc1, 0x186, 0x4c1], 1),
            usable(fixed, &[0x309], 1),
            usable(first_fixed, &[0x309], 1),
            // IA32_PMC_GPn_CTR and IA32_PMC_GPn_CFG_A; and IA32_PMC_FXn_CTR.
            usable(new_general, &[0x1900, 0x1901], 4),
            usable(new_fixed, &[0x1980], 4),
        ],
    );
}
