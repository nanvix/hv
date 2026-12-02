// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

/// What every CPU here enumerates in CPUID leaf 7: MD_CLEAR, IBRS_IBPB, L1D_FLUSH, and
/// ARCH_CAPABILITIES.
const LEAF7: u32 = MD_CLEAR | IBRS_IBPB | L1D_FLUSH | ARCH_CAPABILITIES;

#[test]
fn a_cpu_without_arch_capabilities_takes_every_mitigation_that_it_has() {
    let m = Enumerated {
        leaf7_edx: MD_CLEAR | IBRS_IBPB | L1D_FLUSH,
        leaf7_2_edx: 0,
        arch_capabilities: u64::MAX,
    }
    .choose();
    let all = Mitigations {
        ibpb: true,
        l1d_flush: true,
        verw: true,
        rsb_fill: true,
        bhi: Bhi::Clear,
    };
    assert_eq!(
        m, all,
        "IA32_ARCH_CAPABILITIES reads as 0 where it doesn't exist"
    );
}

#[test]
fn an_alder_lake_e_core_needs_verw_for_rfds_and_a_p_core_does_not() {
    // RDCL_NO, SKIP_L1DFL_VMENTRY, MDS_NO, TAA_NO, the MMIO-stale-data NO bits, and BHI_NO.
    let immune = RDCL_NO | SKIP_L1DFL_VMENTRY | MDS_NO | TAA_NO | MMIO_NO | BHI_NO;
    let p_core = Enumerated {
        leaf7_edx: LEAF7,
        leaf7_2_edx: BHI_CTRL,
        arch_capabilities: immune | RFDS_NO,
    };
    let e_core = Enumerated {
        arch_capabilities: immune | RFDS_CLEAR,
        ..p_core
    };
    let (p, e) = (p_core.choose(), e_core.choose());
    assert!(!p.verw && e.verw);
    assert!(p.ibpb && p.rsb_fill && !p.l1d_flush && p.bhi == Bhi::None);
}

#[test]
fn bhi_dis_s_is_preferred_to_clearing_the_history() {
    let cpu = Enumerated {
        leaf7_edx: LEAF7,
        leaf7_2_edx: BHI_CTRL,
        arch_capabilities: 0,
    };
    assert_eq!(cpu.choose().bhi, Bhi::DisableS);
    let older = Enumerated {
        leaf7_2_edx: 0,
        ..cpu
    };
    assert_eq!(older.choose().bhi, Bhi::Clear);
}
