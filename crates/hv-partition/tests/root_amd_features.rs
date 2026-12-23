// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! AMD's features that work through MSRs, or through bits of IA32_EFER: the root's CPUID view shows
//! each exactly where hv lets the root use it. Showing one that hv denies would raise #GP in a root
//! that trusts its CPUID, or drop its write, and hiding one that hv allows would take it away for
//! nothing. The check of CR4's enables (`root_cr`) is their twin.
//!
//! Two features are left out, since the view shows them though hv denies the root their controls
//! (docs/architecture/root-partition.md, "CPUID policy"): Core Performance Boost, which an HWCR bit
//! turns off, and EFER.LMSLE's data-segment limits, which CPUID enumerates by a bit that says that
//! the processor lacks them. So is one that the view hides, the LBR stack's freeze (8000_0022H
//! EAX[2]): it takes bits of IA32_DEBUGCTL, whose writes hv answers bit by bit.

use hv_partition::root::cpuid::{Config, Regs, view};
use hv_partition::root::msr::{self, Kind, Vendor};
use hv_svm::caps::{Raw, discover};

/// A CPUID bit: its leaf, its register (EAX to EDX as 0 to 3), and its number there.
type Feature = (u32, usize, u32);

/// Whether the root's view shows `feature` on a CPU that sets every CPUID bit, with what hv hides
/// from the root on AMD's processors.
fn shown((leaf, reg, bit): Feature) -> bool {
    let all = Regs {
        eax: !0,
        ebx: !0,
        ecx: !0,
        edx: !0,
    };
    let config = Config {
        hide_monitor: false,
        rdtscp: true,
        invpcid: true,
        xsaves: true,
        user_wait: false,
        hide_cet: true,
        hide_tsc_msrs: true,
        hide_rdseed: false,
        cap_addresses: true,
        topology: [0; 6],
        ext_topology: [0; 4],
    };
    let r = view(leaf, 0, all, 0, config);
    [r.eax, r.ebx, r.ecx, r.edx][reg] & (1 << bit) != 0
}

/// Features that work through MSRs (the APM, Vol. 3, E.4, and AMD's PPRs), each with an MSR that it
/// needs, and whether it needs to write it.
const MSR_FEATURES: [(Feature, u32, bool); 49] = [
    ((0x6, 2, 0), 0xe7, false),                 // EffFreq: MPERF
    ((0x7, 1, 1), 0x3b, true),                  // TSC_ADJUST
    ((0x7, 1, 12), 0xc8d, true),                // PQM: QM_EVTSEL
    ((0x7, 1, 15), 0xc90, true),                // PQE: L3_MASK_0
    ((0x7, 2, 7), 0x6a2, true),                 // CET_SS: S_CET
    ((0x7, 3, 28), 0x10b, true),                // L1D_FLUSH: FLUSH_CMD
    ((0x8000_0001, 2, 2), 0xc001_0117, true),   // SVM: VM_HSAVE_PA
    ((0x8000_0001, 2, 9), 0xc001_0140, false),  // OSVW: OSVW_ID_Length
    ((0x8000_0001, 2, 10), 0xc001_1030, true),  // IBS: IbsFetchCtl
    ((0x8000_0001, 2, 13), 0xc001_0074, true),  // WDT: CPU_WATCHDOG_TIMER
    ((0x8000_0001, 2, 15), 0xc000_0105, true),  // LWP: LWP_CFG
    ((0x8000_0001, 2, 19), 0xc001_100c, false), // NodeId: NODE_ID
    ((0x8000_0001, 2, 23), 0xc001_0200, true),  // PerfCtrExtCore: PerfEvtSel0
    ((0x8000_0001, 2, 24), 0xc001_0240, true),  // PerfCtrExtNB: the data fabric's event select 0
    ((0x8000_0001, 2, 26), 0xc001_1027, true),  // DataBkptExt: DR0_ADDR_MASK
    ((0x8000_0001, 2, 27), 0xc001_0280, false), // PerfTsc: PTSC
    ((0x8000_0001, 2, 28), 0xc001_0230, true),  // PerfCtrExtLLC: the L3's event select 0
    ((0x8000_0001, 2, 30), 0xc001_1027, true),  // AddrMaskExt: DR0_ADDR_MASK
    ((0x8000_0007, 1, 1), 0xc000_0410, true),   // SUCCOR: MCA_INTR_CFG
    ((0x8000_0007, 1, 2), 0xc001_10c0, true),   // HWA: C001_10C0H to C001_10DFH
    ((0x8000_0007, 1, 3), 0xc000_2000, true),   // ScalableMca: bank 0's MCA_CTL
    ((0x8000_0007, 1, 15), 0xc000_0420, false), // MCA_QUERY_MSR: MCA_QUERY0
    ((0x8000_0007, 3, 7), 0xc001_0062, true),   // HwPstate: P-state control
    ((0x8000_0007, 3, 10), 0xc000_00e7, false), // EffFreqRO: MPERF_RD_ONLY
    ((0x8000_0007, 3, 11), 0xc001_0080, false), // ProcFeedbackInterface
    ((0x8000_0007, 3, 12), 0xc001_007a, false), // ProcPowerReporting
    ((0x8000_0007, 3, 14), 0xc001_029b, false), // RAPL: the package's energy
    ((0x8000_0007, 3, 16), 0xc001_02b5, true),  // CppcPerfPriority: CPPC_REQUEST_2
    ((0x8000_0008, 1, 1), 0xc000_00e9, false),  // InstRetCntMsr: IRPerfCount
    ((0x8000_0008, 1, 6), 0xc000_0200, true),   // BE: L3QOS_BW_CONTROL_0
    ((0x8000_0008, 1, 12), 0x49, true),         // IBPB: PRED_CMD
    ((0x8000_0008, 1, 14), 0x48, true),         // IBRS: SPEC_CTRL
    ((0x8000_0008, 1, 23), 0xc001_02f1, false), // PPIN
    ((0x8000_0008, 1, 25), 0xc001_011f, true),  // SsbdVirtSpecCtrl: VIRT_SPEC_CTRL
    ((0x8000_0008, 1, 27), 0xc001_02b3, true),  // CPPC: CPPC_REQUEST
    ((0x8000_0008, 1, 31), 0xc000_010f, true),  // Branch sampling: DebugExtnCtl
    ((0x8000_001f, 0, 0), 0xc001_0010, true),   // SME: SYSCFG
    ((0x8000_0021, 0, 13), 0xc000_0108, true),  // PrefetchCtlMsr: PrefetchControl
    ((0x8000_0021, 0, 17), 0xc001_0015, true),  // CpuidUserDis: HWCR
    ((0x8000_0021, 0, 21), 0xc001_0015, true),  // FP512_DOWNGRADE: HWCR
    ((0x8000_0021, 0, 22), 0xc000_0500, true),  // Workload classification
    ((0x8000_0021, 0, 31), 0xc001_102e, true),  // SRSO_MSR_FIX: BP_CFG
    ((0x8000_0021, 2, 3), 0xc001_0023, false),  // ThreadPatchLevel: THREAD_PATCH_LEVEL
    ((0x8000_0021, 2, 10), 0xc001_0015, true),  // SameFpWidthReporting: HWCR
    ((0x8000_0022, 0, 0), 0xc000_0301, true),   // PerfMonV2: the global control
    ((0x8000_0022, 0, 1), 0xc000_010e, true),   // LbrStack: LastBranchStackSelect
    ((0x8000_0022, 2, 0), 0xc001_0800, true), // ActiveUmcMask: the first controller's event select
    ((0x8000_0023, 0, 0), 0xc001_0010, true), // MemHmk: SYSCFG
    ((0x8000_0025, 3, 0), 0xc001_0139, true), // RmpOpt: RMPOPT_BASE
];

#[test]
fn the_view_shows_exactly_the_features_whose_msrs_the_root_may_use() {
    let config = msr::Config {
        spec_ctrl: true,
        forward_tpr: false,
        vendor: Vendor::Amd,
        debugctl: 0,
    };
    for (feature, msr, write) in MSR_FEATURES {
        let usable = !matches!(msr::kind(msr, write, &config), Kind::Gp | Kind::Dropped);
        assert_eq!(shown(feature), usable, "{feature:x?}, MSR {msr:#x}");
    }
}

/// EFER's enables (the APM, Vol. 2, 3.1.7, and AMD's publication 69207), each with the feature that
/// it turns on.
const EFER_FEATURES: [(u32, Feature); 14] = [
    (0, (0x8000_0001, 3, 11)),  // SCE: SYSCALL and SYSRET
    (8, (0x8000_0001, 3, 29)),  // LME: long mode
    (10, (0x8000_0001, 3, 29)), // LMA: long mode
    (11, (0x8000_0001, 3, 20)), // NXE: NX
    (12, (0x8000_0001, 2, 2)),  // SVME: SVM
    (14, (0x8000_0001, 3, 25)), // FFXSR: FFXSR
    (15, (0x8000_0001, 2, 17)), // TCE: TCE
    (17, (0x8000_0008, 1, 8)),  // MCOMMIT: MCOMMIT
    (18, (0x8000_0008, 1, 13)), // INTWB: INT_WBINVD
    (20, (0x8000_0021, 0, 7)),  // UAIE: UpperAddressIgnore
    (21, (0x8000_0021, 0, 8)),  // AIBRSE: AutomaticIBRS
    (22, (0x8000_0021, 0, 26)), // UAI_S6: UpperAddressIgnoreV2
    (23, (0x8000_0021, 0, 26)), // UAI_U_EN: UpperAddressIgnoreV2
    (24, (0x8000_000a, 2, 5)),  // EnhancedTlbi: EnhancedTlbi
];

/// EFER.SVME, which hv keeps from the root, of the bits that hv-svm supplies.
const SVME: u64 = 1 << 12;

#[test]
fn the_view_shows_exactly_the_features_whose_efer_bits_the_root_may_set() {
    // A CPU that sets every feature's bit, with 48-bit addresses, 16 ASIDs, and SVM not disabled.
    let everything = Raw {
        cpuid_1_ecx: !0,
        cpuid_7_ebx: !0,
        cpuid_7_ecx: !0,
        cpuid_d_1_eax: !0,
        cpuid_80000001_ecx: !0,
        cpuid_80000001_edx: !0,
        cpuid_80000008_eax: 0x3030,
        cpuid_80000008_ebx: !0,
        cpuid_8000000a_eax: 1,
        cpuid_8000000a_ebx: 16,
        cpuid_8000000a_edx: !0,
        cpuid_80000021_eax: !0,
        syscfg: 0,
        vm_cr: 0,
    };
    let caps = discover(&everything).expect("everything that hv needs");
    let settable = caps.svm().efer_supported & !SVME;
    let mut covered = 0u64;
    for (enable, feature) in EFER_FEATURES {
        assert_eq!(
            shown(feature),
            settable & (1 << enable) != 0,
            "EFER bit {enable}"
        );
        covered |= 1 << enable;
    }
    assert_eq!(settable & !covered, 0);
}
