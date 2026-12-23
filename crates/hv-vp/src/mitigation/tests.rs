// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

/// CPUID.0's vendor `name`, as CPUID returns it in EBX, EDX, and ECX.
pub(crate) fn vendor(name: &[u8; 12]) -> [u32; 3] {
    let word = |i: usize| u32::from_le_bytes([name[i], name[i + 1], name[i + 2], name[i + 3]]);
    [word(0), word(4), word(8)]
}

/// CPUID.1:EAX for a CPU of family `family` and model `model`, as AMD and Intel encode them.
pub(super) fn leaf1(family: u32, model: u32) -> u32 {
    let (base, extended) = if family >= 0xf {
        (0xf, family - 0xf)
    } else {
        (family, 0)
    };
    (extended << 20) | ((model >> 4) << 16) | (base << 8) | ((model & 0xf) << 4)
}

/// An Intel CPU of family 6 that enumerates no mitigation, which the tests complete.
pub(super) const INTEL: Enumerated = Enumerated {
    vendor: [0x756e_6547, 0x4965_6e69, 0x6c65_746e],
    leaf1_eax: 0x0009_0670,
    leaf1_ecx: 0,
    leaf7_edx: 0,
    leaf7_2_edx: 0,
    arch_capabilities: 0,
    leaf8000_0008_ebx: 0,
    leaf8000_0021_eax: 0,
    leaf8000_0021_ecx: 0,
    sbpb: false,
    bp_spec_reduce_set: false,
    auto_ibrs_set: false,
    lfence_set: false,
};

/// What every CPU here enumerates in CPUID leaf 7: MD_CLEAR, IBRS_IBPB, L1D_FLUSH, and
/// ARCH_CAPABILITIES.
pub(super) const LEAF7: u32 = MD_CLEAR | IBRS_IBPB | L1D_FLUSH | ARCH_CAPABILITIES;

#[test]
fn the_vendor_and_family_read_as_cpuid_encodes_them() {
    let amd = Enumerated {
        vendor: vendor(b"AuthenticAMD"),
        leaf1_eax: leaf1(0x19, 0x21),
        ..INTEL
    };
    assert!(amd.amd());
    let hygon = Enumerated {
        vendor: vendor(b"HygonGenuine"),
        ..amd
    };
    assert!(hygon.amd());
    assert!(!INTEL.amd());
    assert_eq!(INTEL.vendor, vendor(b"GenuineIntel"));
    let other = Enumerated {
        vendor: vendor(b"AuthenticAMd"),
        ..amd
    };
    assert!(!other.amd());
    assert_eq!(INTEL.family(), 6, "family 6 has no extended family");
    for family in [0xf, 0x10, 0x15, 0x17, 0x19, 0x1a] {
        let e = Enumerated {
            leaf1_eax: leaf1(family, 0x21),
            ..amd
        };
        assert_eq!(e.family(), family);
    }
}

#[test]
fn a_cpu_without_arch_capabilities_takes_every_mitigation_that_it_has() {
    let m = Enumerated {
        leaf7_edx: MD_CLEAR | IBRS_IBPB | L1D_FLUSH,
        leaf7_2_edx: 0,
        arch_capabilities: u64::MAX,
        leaf8000_0008_ebx: 0,
        ..INTEL
    }
    .choose();
    let all = Mitigations {
        ibpb: true,
        l1d_flush: true,
        verw: true,
        rsb_fill: true,
        bhi: Bhi::Clear,
        auto_ibrs: false,
        ibpb_on_exit: false,
        bp_spec_reduce: false,
        lfence_serialize: false,
        zenbleed: false,
        suppress_nobr_pred: false,
        op_cache_fix: false,
        shared_btb_fix: false,
        fp_denorm_fix: false,
        clear_divider: false,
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
        leaf8000_0008_ebx: 0,
        ..INTEL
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
        leaf8000_0008_ebx: 0,
        ..INTEL
    };
    assert_eq!(cpu.choose().bhi, Bhi::DisableS);
    let older = Enumerated {
        leaf7_2_edx: 0,
        ..cpu
    };
    assert_eq!(older.choose().bhi, Bhi::Clear);
}

#[test]
fn hvs_spec_ctrl_sets_only_what_every_cpu_has() {
    let p_core = Enumerated {
        leaf7_edx: LEAF7,
        leaf7_2_edx: BHI_CTRL,
        arch_capabilities: IBRS_ALL,
        leaf8000_0008_ebx: 0,
        ..INTEL
    };
    let both = SpecCtrl::ANY.with(p_core).with(p_core);
    assert_eq!(both.value(), Some(SPEC_CTRL_IBRS | SPEC_CTRL_BHI_DIS_S));
    let older = Enumerated {
        leaf7_2_edx: 0,
        arch_capabilities: 0,
        ..p_core
    };
    let mixed = SpecCtrl::ANY.with(p_core).with(older).value();
    assert_eq!(mixed, Some(0));
    assert!(
        p_core.choose().clears_bhb(mixed),
        "BHI_DIS_S, which the other CPU lacks, gives way to the clear"
    );
    assert!(!p_core.choose().clears_bhb(both.value()));
    let no_msr = Enumerated {
        leaf7_edx: LEAF7 & !IBRS_IBPB,
        ..p_core
    };
    assert_eq!(SpecCtrl::ANY.with(p_core).with(no_msr).value(), None);
}

#[test]
fn a_cpu_that_lacks_a_control_of_hvs_value_cannot_take_it() {
    let p_core = Enumerated {
        leaf7_edx: LEAF7,
        leaf7_2_edx: BHI_CTRL,
        arch_capabilities: IBRS_ALL,
        leaf8000_0008_ebx: 0,
        ..INTEL
    };
    let seen = SpecCtrl::ANY.with(p_core);
    assert!(seen.covers(p_core));
    let late = Enumerated {
        leaf7_2_edx: 0,
        ..p_core
    };
    assert!(
        !seen.covers(late),
        "it lacks BHI_CTRL, which the value sets"
    );
    assert!(seen.with(late).covers(late) && seen.with(late).covers(p_core));
}

#[test]
fn a_cpu_with_only_stibp_or_ssbd_has_the_msr_but_no_ibpb() {
    for bit in [STIBP, SSBD] {
        let e = Enumerated {
            leaf7_edx: bit,
            leaf7_2_edx: 0,
            arch_capabilities: 0,
            leaf8000_0008_ebx: 0,
            ..INTEL
        };
        let value = SpecCtrl::ANY.with(e);
        assert_eq!(value.value(), Some(0), "CPUID.7.0:EDX {bit:#x}");
        assert!(value.covers(e));
        assert!(!e.choose().ibpb);
    }
}

#[test]
fn a_cpu_without_the_msr_runs_no_guest_where_another_has_it() {
    let p_core = Enumerated {
        leaf7_edx: LEAF7,
        leaf7_2_edx: BHI_CTRL,
        arch_capabilities: IBRS_ALL,
        leaf8000_0008_ebx: 0,
        ..INTEL
    };
    let no_msr = Enumerated {
        leaf7_edx: LEAF7 & !IBRS_IBPB,
        leaf7_2_edx: 0,
        arch_capabilities: 0,
        leaf8000_0008_ebx: 0,
        ..INTEL
    };
    let mixed = SpecCtrl::shared(&[no_msr, p_core]);
    assert_eq!(
        mixed.value(),
        Some(SPEC_CTRL_IBRS | SPEC_CTRL_BHI_DIS_S),
        "the MSR is switched where it exists"
    );
    assert!(mixed.covers(p_core) && !mixed.covers(no_msr));
    let none = SpecCtrl::shared(&[no_msr, no_msr]);
    assert_eq!(none.value(), None);
    assert!(none.covers(no_msr));
}

#[test]
fn a_late_cpu_with_the_msr_runs_no_guest_where_hv_leaves_it_alone() {
    let no_msr = Enumerated {
        leaf7_edx: LEAF7 & !IBRS_IBPB,
        leaf7_2_edx: 0,
        arch_capabilities: 0,
        leaf8000_0008_ebx: 0,
        ..INTEL
    };
    let none = SpecCtrl::shared(&[no_msr]);
    assert_eq!(none.value(), None);
    let late = Enumerated {
        leaf7_edx: LEAF7,
        leaf7_2_edx: BHI_CTRL,
        arch_capabilities: IBRS_ALL,
        leaf8000_0008_ebx: 0,
        ..INTEL
    };
    assert!(
        !none.covers(late),
        "hv wouldn't switch the MSR, so its guests' writes would stay in hv"
    );
    for bit in [STIBP, SSBD] {
        let late = Enumerated {
            leaf7_edx: no_msr.leaf7_edx | bit,
            ..no_msr
        };
        assert!(!none.covers(late), "CPUID.7.0:EDX {bit:#x}");
    }
}

#[test]
fn only_cpus_with_the_boot_cpus_spec_ctrl_controls_run_children() {
    let boot = Enumerated {
        leaf7_edx: LEAF7,
        leaf7_2_edx: BHI_CTRL,
        arch_capabilities: IBRS_ALL,
        leaf8000_0008_ebx: 0,
        ..INTEL
    };
    assert!(boot.same_controls(boot));
    let without_bhi_ctrl = Enumerated {
        leaf7_2_edx: 0,
        ..boot
    };
    assert!(
        !boot.same_controls(without_bhi_ctrl),
        "a child's BHI_DIS_S would fault there"
    );
    assert!(!without_bhi_ctrl.same_controls(boot));
    let with_stibp = Enumerated {
        leaf7_edx: LEAF7 | STIBP,
        ..boot
    };
    assert!(!boot.same_controls(with_stibp));
    for bit in 0..5 {
        let other = Enumerated {
            leaf7_2_edx: BHI_CTRL ^ (1 << bit),
            ..boot
        };
        assert!(!boot.same_controls(other), "CPUID.7.2:EDX bit {bit}");
    }
    let other_mitigations = Enumerated {
        leaf7_edx: LEAF7 & !MD_CLEAR,
        leaf7_2_edx: BHI_CTRL | (1 << 5),
        arch_capabilities: 0,
        leaf8000_0008_ebx: 0,
        ..INTEL
    };
    assert!(
        boot.same_controls(other_mitigations),
        "only the MSR's controls count"
    );
}

/// What an AMD CPU enumerates in CPUID leaf 80000008H's EBX: IBPB, IBRS, STIBP, and SSBD.
const AMD_EBX: u32 = AMD_IBPB | AMD_IBRS | AMD_STIBP | AMD_SSBD;

#[test]
fn an_amd_cpu_has_ibpb_and_the_msr_from_leaf_80000008h() {
    let amd = amd_cpu(0x19);
    assert!(amd.choose().ibpb);
    let value = SpecCtrl::shared(&[amd, amd]);
    assert_eq!(
        value.value(),
        Some(SPEC_CTRL_IBRS),
        "hv switches IA32_SPEC_CTRL, with AMD's IBRS"
    );
    assert!(value.covers(amd));
    for (bit, ibrs) in [(AMD_IBRS, SPEC_CTRL_IBRS), (AMD_STIBP, 0), (AMD_SSBD, 0)] {
        let e = Enumerated {
            leaf8000_0008_ebx: bit,
            ..amd
        };
        assert_eq!(
            SpecCtrl::shared(&[e]).value(),
            Some(ibrs),
            "CPUID.80000008H:EBX {bit:#x}"
        );
    }
    let without = Enumerated {
        leaf8000_0008_ebx: AMD_IBPB,
        ..amd
    };
    assert!(without.choose().ibpb);
    assert_eq!(SpecCtrl::shared(&[without]).value(), None);
    assert!(
        !SpecCtrl::shared(&[without]).covers(amd),
        "hv would leave the MSR alone where the late CPU has it"
    );
}

#[test]
fn amd_cpus_with_different_spec_ctrl_controls_dont_both_run_children() {
    let amd = Enumerated {
        leaf7_edx: 0,
        leaf7_2_edx: 0,
        arch_capabilities: 0,
        leaf8000_0008_ebx: AMD_EBX,
        ..INTEL
    };
    assert!(amd.same_controls(amd));
    let with_psfd = Enumerated {
        leaf8000_0008_ebx: AMD_EBX | AMD_PSFD,
        ..amd
    };
    assert!(!amd.same_controls(with_psfd));
    let without_ibpb = Enumerated {
        leaf8000_0008_ebx: AMD_EBX & !AMD_IBPB,
        ..amd
    };
    assert!(
        amd.same_controls(without_ibpb),
        "IBPB is a command of IA32_PRED_CMD, not a control"
    );
}

#[test]
fn amd_cpus_that_differ_in_what_a_childs_cpuid_offers_dont_both_run_children() {
    let amd = amd_cpu(0x19);
    assert!(amd.runs_children(amd));
    // IBPB, which a child's CPUID offers: its IBPB would raise #GP on the CPU without it.
    let without_ibpb = Enumerated {
        leaf8000_0008_ebx: AMD_EBX & !AMD_IBPB,
        ..amd
    };
    assert!(!without_ibpb.runs_children(amd) && !amd.runs_children(without_ibpb));
    // The hints (16 to 19), SSB_NO (26), BTC_NO (29), and IBPB_RET (30): a child that skips a
    // mitigation on the boot CPU's word would run without it on the other CPU.
    for bit in [16, 17, 18, 19, 26, 29, 30] {
        let other = Enumerated {
            leaf8000_0008_ebx: AMD_EBX | (1 << bit),
            ..amd
        };
        assert!(!other.runs_children(amd), "EBX bit {bit}");
    }
    // A bit that a child's CPUID doesn't offer, such as VIRT_SSBD (25) or IRPERF (1), doesn't
    // count.
    for bit in [1, 25] {
        let other = Enumerated {
            leaf8000_0008_ebx: AMD_EBX | (1 << bit),
            ..amd
        };
        assert!(other.runs_children(amd), "EBX bit {bit}");
    }
}

#[test]
fn intel_cpus_that_differ_in_what_a_childs_cpuid_offers_dont_both_run_children() {
    let intel = Enumerated {
        leaf7_edx: LEAF7,
        leaf7_2_edx: BHI_CTRL | MCDT_NO,
        ..INTEL
    };
    assert!(intel.runs_children(intel));
    // MD_CLEAR: a child's VERW clears the CPU's buffers only on a CPU that has it.
    let without_md_clear = Enumerated {
        leaf7_edx: LEAF7 & !MD_CLEAR,
        ..intel
    };
    assert!(!without_md_clear.runs_children(intel) && !intel.runs_children(without_md_clear));
    // MCDT_NO: a child that trusts its timing not to depend on MXCSR would run where it does.
    let without_mcdt_no = Enumerated {
        leaf7_2_edx: BHI_CTRL,
        ..intel
    };
    assert!(!without_mcdt_no.runs_children(intel));
    // L1D_FLUSH, which a child's CPUID doesn't offer, doesn't count.
    let without_l1d_flush = Enumerated {
        leaf7_edx: LEAF7 & !L1D_FLUSH,
        ..intel
    };
    assert!(without_l1d_flush.runs_children(intel));
}

/// An AMD CPU of family `family` that enumerates `AMD_EBX` in leaf 80000008H and nothing else: no
/// Automatic IBRS, and none of the bits that tell that a vulnerability doesn't affect it.
pub(super) fn amd_cpu(family: u32) -> Enumerated {
    Enumerated {
        vendor: vendor(b"AuthenticAMD"),
        leaf1_eax: leaf1(family, 0x21),
        leaf8000_0008_ebx: AMD_EBX,
        ..INTEL
    }
}

#[test]
fn ia32_spec_ctrl_takes_the_bits_of_the_controls_that_the_cpu_enumerates() {
    assert_eq!(INTEL.spec_ctrl_bits(), 0, "no MSR, no bit");
    let intel = Enumerated {
        leaf7_edx: LEAF7,
        ..INTEL
    };
    // Intel's CPUs with the MSR take STIBP's bit without the control: WRMSR ignores it.
    assert_eq!(
        intel.spec_ctrl_bits(),
        SPEC_CTRL_IBRS | SPEC_CTRL_STIBP,
        "IBRS_IBPB alone"
    );
    let ssbd = Enumerated {
        leaf7_edx: SSBD,
        ..INTEL
    };
    assert_eq!(
        ssbd.spec_ctrl_bits(),
        SPEC_CTRL_STIBP | SPEC_CTRL_SSBD,
        "SSBD alone"
    );
    let every = Enumerated {
        leaf7_edx: IBRS_IBPB | STIBP | SSBD,
        leaf7_2_edx: SPEC_CTRL_CONTROLS | MCDT_NO,
        ..INTEL
    };
    assert_eq!(
        every.spec_ctrl_bits(),
        0x5ff,
        "IBRS, STIBP, SSBD, IPRED, RRSBA, PSFD, DDPD_U, and BHI_DIS_S, but not MCDT_NO's bit"
    );
    let amd = amd_cpu(0x19);
    assert_eq!(
        amd.spec_ctrl_bits(),
        SPEC_CTRL_IBRS | SPEC_CTRL_STIBP | SPEC_CTRL_SSBD,
        "IBPB is no control"
    );
    // AMD's CPUs with IBRS or STIBP take both bits; with neither, SSBD's alone.
    for ebx in [AMD_IBRS, AMD_STIBP] {
        let one = Enumerated {
            leaf8000_0008_ebx: ebx,
            ..amd
        };
        assert_eq!(
            one.spec_ctrl_bits(),
            SPEC_CTRL_IBRS | SPEC_CTRL_STIBP,
            "EBX {ebx:#x}"
        );
    }
    let amd_ssbd = Enumerated {
        leaf8000_0008_ebx: AMD_SSBD,
        ..amd
    };
    assert_eq!(amd_ssbd.spec_ctrl_bits(), SPEC_CTRL_SSBD);
    let with_psfd = Enumerated {
        leaf8000_0008_ebx: AMD_EBX | AMD_PSFD,
        ..amd
    };
    assert_eq!(with_psfd.spec_ctrl_bits(), 0x87);
    let other_facts = Enumerated {
        leaf8000_0008_ebx: AMD_EBX | AMD_BTC_NO,
        ..amd
    };
    assert!(other_facts.same_controls(amd));
    assert_eq!(other_facts.spec_ctrl_bits(), amd.spec_ctrl_bits());
}

#[test]
fn a_zen_4_cpu_takes_automatic_ibrs_verw_and_ibpb_after_a_childs_exits() {
    let zen4 = Enumerated {
        leaf8000_0021_eax: AMD_AUTO_IBRS,
        ..amd_cpu(0x19)
    };
    let expected = Mitigations {
        ibpb: true,
        l1d_flush: false,
        verw: true,
        rsb_fill: true,
        bhi: Bhi::None,
        auto_ibrs: true,
        ibpb_on_exit: true,
        bp_spec_reduce: false,
        lfence_serialize: true,
        zenbleed: false,
        suppress_nobr_pred: false,
        op_cache_fix: false,
        shared_btb_fix: false,
        fp_denorm_fix: false,
        clear_divider: false,
    };
    assert_eq!(
        zen4.choose(),
        expected,
        "TSA asks for VERW, SRSO for IBPB after exits, and LFENCE for DE_CFG's bit"
    );
    let fixed = Enumerated {
        leaf8000_0021_eax: AMD_AUTO_IBRS | AMD_SRSO_NO,
        leaf8000_0021_ecx: AMD_TSA_NO,
        ..zen4
    };
    let m = fixed.choose();
    assert!(!m.verw && !m.ibpb_on_exit && !m.bp_spec_reduce && m.auto_ibrs);
}

#[test]
fn tsa_goes_by_the_bits_of_the_variants_that_affect_the_family() {
    // The paper names 19h and 1Ah; a later family counts until its bits say otherwise.
    for family in [0x19, 0x1a, 0x1b] {
        let cpu = amd_cpu(family);
        assert!(cpu.choose().verw, "family {family:#x} without TSA's bits");
        let unaffected = Enumerated {
            leaf8000_0021_ecx: AMD_TSA_NO,
            ..cpu
        };
        assert!(
            !unaffected.choose().verw,
            "family {family:#x} with them all"
        );
        for bit in [1 << 1, 1 << 2] {
            let partly = Enumerated {
                leaf8000_0021_ecx: AMD_TSA_NO & !bit,
                ..cpu
            };
            assert!(partly.choose().verw, "family {family:#x} without {bit:#x}");
        }
    }
    let zen4 = Enumerated {
        leaf8000_0021_ecx: AMD_TSA_SQ_L1_NO,
        ..amd_cpu(0x19)
    };
    assert!(
        !zen4.choose().verw,
        "TSA_FILL doesn't affect family 19h, which never sets TSA_FILL_NO"
    );
    let zen5 = Enumerated {
        leaf8000_0021_ecx: AMD_TSA_SQ_L1_NO,
        ..amd_cpu(0x1a)
    };
    assert!(zen5.choose().verw, "family 1Ah without TSA_FILL_NO");
}

#[test]
fn a_cpu_with_bpspecreduce_takes_it_for_srso_instead_of_ibpb_after_exits() {
    let zen5 = Enumerated {
        leaf8000_0008_ebx: AMD_EBX | AMD_BTC_NO,
        leaf8000_0021_eax: AMD_AUTO_IBRS | AMD_SRSO_MSR_FIX,
        bp_spec_reduce_set: true,
        ..amd_cpu(0x1a)
    };
    let m = zen5.choose();
    assert!(m.bp_spec_reduce && !m.ibpb_on_exit && m.verw);
    let dropped = Enumerated {
        bp_spec_reduce_set: false,
        ..zen5
    };
    let m = dropped.choose();
    assert!(
        m.bp_spec_reduce && m.ibpb_on_exit,
        "IBPB after exits where the bit doesn't read back set"
    );
    let srso_no = Enumerated {
        leaf8000_0021_eax: AMD_AUTO_IBRS | AMD_SRSO_MSR_FIX | AMD_SRSO_NO,
        ..dropped
    };
    let m = srso_no.choose();
    assert!(!m.bp_spec_reduce && !m.ibpb_on_exit);
}

#[test]
fn a_zen_2_cpu_takes_ibpb_after_a_childs_exits_for_branch_type_confusion_and_srso() {
    let zen2 = amd_cpu(0x17);
    let m = zen2.choose();
    assert!(m.ibpb_on_exit && !m.auto_ibrs && !m.bp_spec_reduce && !m.verw);
    let srso_only = Enumerated {
        leaf8000_0008_ebx: AMD_EBX | AMD_BTC_NO,
        ..zen2
    };
    assert!(
        srso_only.choose().ibpb_on_exit,
        "SRSO still needs it without Branch Type Confusion"
    );
    let neither = Enumerated {
        leaf8000_0021_eax: AMD_SRSO_NO,
        ..srso_only
    };
    assert!(!neither.choose().ibpb_on_exit);
    let without_ibpb = Enumerated {
        leaf8000_0008_ebx: AMD_EBX & !AMD_IBPB,
        ..zen2
    };
    assert!(!without_ibpb.choose().ibpb_on_exit);
    let hygon = Enumerated {
        vendor: vendor(b"HygonGenuine"),
        ..amd_cpu(0x18)
    };
    assert!(hygon.choose().ibpb_on_exit && !hygon.choose().verw);
}

#[test]
fn amds_vulnerabilities_go_by_family() {
    let bulldozer = amd_cpu(0x15).choose();
    assert!(
        bulldozer.ibpb_on_exit && !bulldozer.verw,
        "Branch Type Confusion and SRSO, but not TSA"
    );
    let zen3 = Enumerated {
        leaf8000_0021_eax: AMD_SRSO_MSR_FIX,
        bp_spec_reduce_set: true,
        ..amd_cpu(0x19)
    }
    .choose();
    assert!(zen3.verw && zen3.bp_spec_reduce && !zen3.ibpb_on_exit);
    // Branch Type Confusion counts on every family but 19h that doesn't enumerate BTC_NO, the
    // strict side of AMD's paper, which names 15h to 17h and predates 1Ah.
    for family in [0x10, 0x1a, 0x1b] {
        let cpu = Enumerated {
            leaf8000_0021_eax: AMD_SRSO_MSR_FIX,
            bp_spec_reduce_set: true,
            ..amd_cpu(family)
        };
        let m = cpu.choose();
        assert!(m.ibpb_on_exit, "family {family:#x}, without BTC_NO");
        let btc_no = Enumerated {
            leaf8000_0008_ebx: AMD_EBX | AMD_BTC_NO,
            ..cpu
        };
        assert!(
            !btc_no.choose().ibpb_on_exit,
            "family {family:#x}, with BTC_NO"
        );
    }
    let later = amd_cpu(0x1b).choose();
    assert!(
        later.verw && later.ibpb_on_exit && !later.bp_spec_reduce,
        "TSA and SRSO, without their bits, and no BpSpecReduce without SRSO_MSR_FIX"
    );
    // SRSO counts on every family without SRSO_NO, as the strict side of AMD's paper, which names
    // no families.
    for family in [0x15, 0x17, 0x19, 0x1a, 0x1b] {
        let fixed = Enumerated {
            leaf8000_0021_eax: AMD_SRSO_MSR_FIX,
            ..amd_cpu(family)
        };
        assert!(fixed.choose().bp_spec_reduce, "family {family:#x}");
        let srso_no = Enumerated {
            leaf8000_0021_eax: AMD_SRSO_MSR_FIX | AMD_SRSO_NO,
            ..fixed
        };
        assert!(
            !srso_no.choose().bp_spec_reduce,
            "family {family:#x}, SRSO_NO"
        );
    }
}

#[test]
fn an_amd_cpu_takes_none_of_intels_l1tf_mds_or_bhi_mitigations() {
    let leaves = Enumerated {
        leaf7_edx: MD_CLEAR | L1D_FLUSH | ARCH_CAPABILITIES,
        ..amd_cpu(0x17)
    };
    let m = leaves.choose();
    assert!(!m.l1d_flush && !m.verw && m.bhi == Bhi::None);
    let intel = Enumerated {
        vendor: INTEL.vendor,
        leaf1_eax: INTEL.leaf1_eax,
        ..leaves
    };
    let m = intel.choose();
    assert!(m.l1d_flush && m.verw && m.bhi == Bhi::Clear);
    assert!(!m.ibpb_on_exit, "IBPB after exits is AMD's");
}

#[test]
fn hvs_value_sets_amds_ibrs_wherever_every_cpu_has_it() {
    let zen4 = Enumerated {
        leaf8000_0021_eax: AMD_AUTO_IBRS,
        ..amd_cpu(0x19)
    };
    let zen3 = amd_cpu(0x19);
    for cpus in [[zen4, zen4], [zen3, zen3], [zen4, zen3]] {
        let value = SpecCtrl::shared(&cpus);
        assert_eq!(
            value.value(),
            Some(SPEC_CTRL_IBRS),
            "hv's write after every exit arms AMD's IBRS"
        );
        assert!(
            value.covers(zen3),
            "a CPU without Automatic IBRS runs with IBRS, also when it comes online later"
        );
    }
    let no_ibrs = Enumerated {
        leaf8000_0008_ebx: AMD_IBPB | AMD_SSBD,
        ..zen3
    };
    assert!(
        !SpecCtrl::shared(&[zen4]).covers(no_ibrs),
        "a late CPU without IBRS can't take a value that sets it"
    );
    assert_eq!(
        SpecCtrl::shared(&[zen3, no_ibrs]).value(),
        Some(0),
        "IBRS goes in only where every CPU can hold it"
    );
}

#[test]
fn the_model_reads_as_the_cpus_vendor_encodes_it() {
    for (family, model) in [
        (0x17, 0x01),
        (0x17, 0x31),
        (0x17, 0xa0),
        (0x19, 0x61),
        (0xf, 0x6b),
    ] {
        let e = Enumerated {
            leaf1_eax: leaf1(family, model),
            ..amd_cpu(family)
        };
        assert_eq!(e.model(), model, "family {family:#x}");
    }
    // Below base family 0Fh, the extended model counts only in Intel's family 6. The signatures are
    // Tiger Lake's UP3 and UP4, H35, and H, an Alder Lake-S, and a Granite Rapids.
    for (signature, model) in [
        (0x0008_06c1, 0x8c),
        (0x0008_06c2, 0x8c),
        (0x0008_06d1, 0x8d),
        (0x0009_0672, 0x97),
        (0x000a_06d1, 0xad),
    ] {
        let intel = Enumerated {
            leaf1_eax: signature,
            ..INTEL
        };
        assert_eq!((intel.family(), intel.model()), (6, model));
        let amd = Enumerated {
            leaf1_eax: signature,
            ..amd_cpu(6)
        };
        assert_eq!((amd.family(), amd.model()), (6, model & 0xf));
    }
}

#[test]
fn zen_1_and_zen_2_take_their_fixes_by_model() {
    let cpu = |model: u32| Enumerated {
        leaf1_eax: leaf1(0x17, model),
        ..amd_cpu(0x17)
    };
    for model in [0x01, 0x08, 0x11, 0x18, 0x20, 0x2f, 0x50, 0x5f] {
        let m = cpu(model).choose();
        assert!(
            m.fp_denorm_fix && m.clear_divider,
            "Zen 1, model {model:#x}"
        );
        assert!(
            !m.zenbleed && !m.suppress_nobr_pred && !m.op_cache_fix,
            "Zen 1, model {model:#x}"
        );
    }
    for model in [
        0x30, 0x31, 0x47, 0x4f, 0x60, 0x68, 0x71, 0x7f, 0x90, 0x91, 0xa0, 0xaf,
    ] {
        let m = cpu(model).choose();
        assert!(
            m.zenbleed && m.suppress_nobr_pred && m.op_cache_fix,
            "Zen 2, model {model:#x}"
        );
        assert!(
            !m.fp_denorm_fix && !m.clear_divider,
            "Zen 2, model {model:#x}"
        );
    }
    for model in [0x80, 0x8f, 0x92, 0x9f, 0xb0] {
        let m = cpu(model).choose();
        assert!(
            !m.zenbleed && !m.fp_denorm_fix && !m.clear_divider,
            "family 17h, model {model:#x}, is neither"
        );
    }
    let zen3 = amd_cpu(0x19).choose();
    assert!(!zen3.zenbleed && !zen3.fp_denorm_fix && !zen3.clear_divider);
    let hygon = Enumerated {
        vendor: vendor(b"HygonGenuine"),
        leaf1_eax: leaf1(0x18, 0x01),
        ..amd_cpu(0x18)
    }
    .choose();
    assert!(
        !hygon.fp_denorm_fix && !hygon.clear_divider,
        "Linux's lists are AMD's family 17h"
    );
    let intel = Enumerated {
        leaf1_eax: leaf1(0x17, 0x01),
        ..INTEL
    };
    assert!(!intel.choose().clear_divider, "the fixes are AMD's");
}

#[test]
fn amd_cpus_below_zen_2_run_the_root_but_no_children() {
    let cpu = |family: u32, model: u32| Enumerated {
        leaf1_eax: leaf1(family, model),
        ..amd_cpu(family)
    };
    for (family, model) in [
        (0x10, 0x02),
        (0x15, 0x02),
        (0x16, 0x30),
        (0x17, 0x01),
        (0x17, 0x08),
        (0x17, 0x18),
        (0x17, 0x2f),
        (0x17, 0x50),
        (0x17, 0x5f),
    ] {
        let e = cpu(family, model);
        assert!(e.below_floor(), "family {family:#x}, model {model:#x}");
        assert!(!e.runs_children(e), "family {family:#x}, model {model:#x}");
        assert!(
            SpecCtrl::shared(&[e]).covers(e),
            "the root still runs there"
        );
    }
    let hygon = Enumerated {
        vendor: vendor(b"HygonGenuine"),
        ..cpu(0x18, 0x01)
    };
    assert!(
        hygon.below_floor() && !hygon.runs_children(hygon),
        "Hygon's family 18h is Zen 1's design"
    );
    for (family, model) in [
        (0x17, 0x30),
        (0x17, 0x71),
        (0x17, 0xa0),
        (0x17, 0x80),
        (0x19, 0x01),
        (0x19, 0x61),
        (0x1a, 0x02),
    ] {
        let e = cpu(family, model);
        assert!(!e.below_floor(), "family {family:#x}, model {model:#x}");
        assert!(e.runs_children(e), "family {family:#x}, model {model:#x}");
    }
    let zen2 = cpu(0x17, 0x31);
    let with_psfd = Enumerated {
        leaf8000_0008_ebx: AMD_EBX | AMD_PSFD,
        ..zen2
    };
    assert!(
        !with_psfd.runs_children(zen2),
        "above the floor, the controls must still be the boot CPU's"
    );
    let nested = |e: Enumerated| Enumerated {
        leaf1_ecx: HYPERVISOR,
        ..e
    };
    for e in [cpu(0x17, 0x01), cpu(0x6, 0x6), hygon] {
        assert!(
            !nested(e).below_floor() && nested(e).runs_children(nested(e)),
            "under a hypervisor, such as QEMU's TCG with AMD's family 6, the offer decides"
        );
    }
    let intel = Enumerated {
        leaf1_eax: leaf1(0xf, 0x04),
        ..INTEL
    };
    assert!(
        !intel.below_floor() && intel.runs_children(intel),
        "the floor is AMD's"
    );
}

#[test]
fn zen_1_and_zen_2_have_erratum_1386s_xsaves_by_model() {
    let cpu = |model: u32| Enumerated {
        leaf1_eax: leaf1(0x17, model),
        ..amd_cpu(0x17)
    };
    for model in [
        0x01, 0x08, 0x18, 0x2f, 0x50, 0x5f, 0x30, 0x31, 0x47, 0x60, 0x71, 0x90, 0x91, 0xa0, 0xaf,
    ] {
        assert!(cpu(model).xsaves_broken(), "family 17h, model {model:#x}");
    }
    for model in [0x80, 0x8f, 0x92, 0xb0] {
        assert!(
            !cpu(model).xsaves_broken(),
            "family 17h, model {model:#x}, is on neither list"
        );
    }
    assert!(!amd_cpu(0x19).xsaves_broken() && !amd_cpu(0x1a).xsaves_broken());
    let hygon = Enumerated {
        vendor: vendor(b"HygonGenuine"),
        leaf1_eax: leaf1(0x18, 0x01),
        ..amd_cpu(0x18)
    };
    assert!(!hygon.xsaves_broken(), "Linux's lists are AMD's family 17h");
    let intel = Enumerated {
        leaf1_eax: leaf1(0x17, 0x01),
        ..INTEL
    };
    assert!(!intel.xsaves_broken(), "the erratum is AMD's");
}

#[test]
fn zen_5_and_zen_2s_model_47h_have_a_broken_rdseed() {
    let cpu = |family: u32, model: u32| Enumerated {
        leaf1_eax: leaf1(family, model),
        ..amd_cpu(family)
    };
    for model in [
        0x00, 0x02, 0x11, 0x2f, 0x40, 0x44, 0x4f, 0x60, 0x70, 0x7f, 0xd0, 0xd7,
    ] {
        assert!(cpu(0x1a, model).rdseed_broken(), "Zen 5, model {model:#x}");
    }
    assert!(cpu(0x17, 0x47).rdseed_broken(), "Zen 2's model 47h");
    // The other models of family 1Ah are Zen 6's, or on no list; Zen 2's other models, Zen 3, and
    // Zen 4 have no such erratum.
    for (family, model) in [
        (0x1a, 0x30),
        (0x1a, 0x3f),
        (0x1a, 0x50),
        (0x1a, 0x5f),
        (0x1a, 0x80),
        (0x1a, 0xcf),
        (0x1a, 0xd8),
        (0x17, 0x31),
        (0x17, 0x46),
        (0x17, 0x71),
        (0x19, 0x21),
        (0x19, 0x47),
    ] {
        assert!(
            !cpu(family, model).rdseed_broken(),
            "family {family:#x}, model {model:#x}"
        );
    }
    let intel = Enumerated {
        leaf1_eax: leaf1(0x1a, 0x02),
        ..INTEL
    };
    assert!(!intel.rdseed_broken(), "the lists are AMD's");
}

#[test]
fn lfence_is_made_serializing_on_amd_unless_it_always_is() {
    assert!(amd_cpu(0x17).choose().lfence_serialize);
    let always = Enumerated {
        leaf8000_0021_eax: AMD_LFENCE_SERIALIZING,
        ..amd_cpu(0x19)
    };
    assert!(!always.choose().lfence_serialize);
    assert!(
        !INTEL.choose().lfence_serialize,
        "LFENCE is serializing on Intel's CPUs"
    );
}

#[test]
fn zen_4_takes_erratum_1485s_workaround_by_model() {
    let cpu = |model: u32| Enumerated {
        leaf1_eax: leaf1(0x19, model),
        ..amd_cpu(0x19)
    };
    for model in [0x10, 0x11, 0x18, 0x1f, 0x60, 0x61, 0x74, 0x7f, 0xa0, 0xaf] {
        assert!(
            cpu(model).choose().shared_btb_fix,
            "Zen 4, model {model:#x}"
        );
    }
    for model in [0x00, 0x0f, 0x20, 0x21, 0x5f, 0xb0] {
        assert!(
            !cpu(model).choose().shared_btb_fix,
            "Zen 3, or no Zen 4, model {model:#x}"
        );
    }
    let zen5 = Enumerated {
        leaf1_eax: leaf1(0x1a, 0x11),
        ..amd_cpu(0x1a)
    };
    assert!(
        !zen5.choose().shared_btb_fix,
        "Linux's list is family 19h's"
    );
    let intel = Enumerated {
        leaf1_eax: leaf1(0x19, 0x11),
        ..INTEL
    };
    assert!(!intel.choose().shared_btb_fix, "the workaround is AMD's");
}

#[test]
fn zen_2s_and_zen_4s_bits_are_left_to_an_outer_hypervisor() {
    let nested = |e: Enumerated| {
        Enumerated {
            leaf1_ecx: HYPERVISOR,
            ..e
        }
        .choose()
    };
    let zen2 = Enumerated {
        leaf1_eax: leaf1(0x17, 0x31),
        ..amd_cpu(0x17)
    };
    let bare = zen2.choose();
    assert!(bare.zenbleed && bare.suppress_nobr_pred && bare.op_cache_fix);
    let m = nested(zen2);
    assert!(
        !m.zenbleed && !m.suppress_nobr_pred && !m.op_cache_fix,
        "the outer hypervisor owns Zen 2's bits"
    );
    assert!(
        m.lfence_serialize,
        "Linux sets LFENCE_SERIALIZE under a hypervisor too"
    );
    let zen4 = Enumerated {
        leaf1_eax: leaf1(0x19, 0x11),
        ..amd_cpu(0x19)
    };
    assert!(zen4.choose().shared_btb_fix);
    assert!(
        !nested(zen4).shared_btb_fix,
        "the outer hypervisor owns Zen 4's bit"
    );
    let zen1 = nested(amd_cpu(0x17));
    assert!(
        zen1.fp_denorm_fix && zen1.clear_divider,
        "Linux sets Zen 1's fix against FPDSS under a hypervisor too"
    );
    assert_eq!(
        nested(INTEL),
        INTEL.choose(),
        "nothing changes on Intel's CPUs"
    );
}

/// hv's IA32_SPEC_CTRL with IBRS, and without.
pub(super) const WITH_IBRS: SpecCtrl = SpecCtrl {
    msr: true,
    ibrs: true,
    bhi_dis_s: false,
};
pub(super) const NO_IBRS: SpecCtrl = SpecCtrl {
    msr: true,
    ibrs: false,
    bhi_dis_s: false,
};

/// No gap.
pub(super) const NONE: Gaps = Gaps {
    branch_target: false,
    ibpb: false,
    ibpb_brtype: false,
    ibpb_ret: false,
    tsa: false,
    tsa_unknown: false,
    lfence: false,
    l1tf: false,
    mds: false,
    mmio: false,
    rfds: false,
    gds: false,
};

#[test]
fn an_up_to_date_cpu_lacks_nothing() {
    let intel = Enumerated {
        leaf7_edx: LEAF7,
        arch_capabilities: RDCL_NO | IBRS_ALL | MDS_NO | TAA_NO | MMIO_NO | BHI_NO | RFDS_NO,
        ..INTEL
    };
    assert_eq!(intel.gaps(WITH_IBRS), NONE);
    assert!(!intel.gaps(WITH_IBRS).any());
    let zen5 = Enumerated {
        leaf1_eax: leaf1(0x1a, 0x11),
        leaf8000_0008_ebx: AMD_EBX | AMD_IBPB_RET,
        leaf8000_0021_eax: AMD_AUTO_IBRS | AMD_ERAPS | AMD_SRSO_NO | AMD_VERW_CLEAR,
        leaf8000_0021_ecx: AMD_TSA_NO,
        auto_ibrs_set: true,
        lfence_set: true,
        ..amd_cpu(0x1a)
    };
    assert_eq!(
        zen5.gaps(NO_IBRS),
        NONE,
        "Automatic IBRS protects hv without IBRS in its value"
    );
}

#[test]
fn an_intel_cpu_lacks_what_its_microcode_doesnt_enumerate() {
    let old = INTEL.gaps(SpecCtrl {
        msr: false,
        ibrs: false,
        bhi_dis_s: false,
    });
    let expected = Gaps {
        branch_target: true,
        ibpb: true,
        l1tf: true,
        mds: true,
        mmio: true,
        rfds: true,
        ..NONE
    };
    assert_eq!(
        old, expected,
        "nothing enumerated, as before 2018's microcode"
    );
    assert!(old.any());
    let cpu = |leaf7_edx: u32, caps: u64| {
        Enumerated {
            leaf7_edx: leaf7_edx | ARCH_CAPABILITIES,
            arch_capabilities: caps,
            ..INTEL
        }
        .gaps(WITH_IBRS)
    };
    assert!(cpu(MD_CLEAR | IBRS_IBPB, 0).l1tf, "L1TF, without L1D_FLUSH");
    assert!(!cpu(LEAF7, 0).l1tf);
    assert!(!cpu(MD_CLEAR | IBRS_IBPB, RDCL_NO).l1tf);
    assert!(!cpu(MD_CLEAR | IBRS_IBPB, SKIP_L1DFL_VMENTRY).l1tf);
    assert!(cpu(IBRS_IBPB | L1D_FLUSH, 0).mds, "MDS, without MD_CLEAR");
    assert!(!cpu(LEAF7, 0).mds);
    assert!(!cpu(IBRS_IBPB | L1D_FLUSH, MDS_NO | TAA_NO).mds);
    let spared = MDS_NO | TAA_NO | MMIO_NO;
    assert!(!cpu(IBRS_IBPB | L1D_FLUSH, spared).mmio);
    assert!(
        cpu(IBRS_IBPB | L1D_FLUSH, MDS_NO | TAA_NO).mmio,
        "MMIO stale data, without FB_CLEAR"
    );
    assert!(!cpu(IBRS_IBPB | L1D_FLUSH, MDS_NO | TAA_NO | FB_CLEAR).mmio);
    assert!(
        !cpu(LEAF7, 0).mmio,
        "MD_CLEAR with L1D_FLUSH implies FB_CLEAR where MDS affects the CPU"
    );
    assert!(
        cpu(LEAF7, MDS_NO | TAA_NO).mmio,
        "but not where MDS spares it"
    );
    assert!(cpu(LEAF7, spared).rfds, "RFDS, without RFDS_CLEAR");
    assert!(!cpu(LEAF7, spared | RFDS_CLEAR).rfds);
    assert!(!cpu(LEAF7, spared | RFDS_NO).rfds);
    assert!(cpu(MD_CLEAR | L1D_FLUSH, 0).ibpb);
    let eibrs = cpu(LEAF7, IBRS_ALL);
    assert!(!eibrs.branch_target && !eibrs.ibpb);
    let legacy = Enumerated {
        leaf7_edx: LEAF7,
        ..INTEL
    };
    assert!(
        legacy.gaps(NO_IBRS).branch_target,
        "hv's value holds no IBRS without enhanced IBRS"
    );
}

#[test]
fn gather_data_sampling_affects_intels_listed_models_until_the_microcode_fixes_it() {
    let cpu = |signature: u32, caps: u64| Enumerated {
        leaf1_eax: signature,
        leaf1_ecx: AVX,
        leaf7_edx: LEAF7,
        arch_capabilities: RDCL_NO | IBRS_ALL | MDS_NO | TAA_NO | MMIO_NO | RFDS_NO | caps,
        ..INTEL
    };
    let affected = Gaps { gds: true, ..NONE };
    // Tiger Lake's signatures: UP3 and UP4, H35, and H.
    let tiger_lake = [0x0008_06c1, 0x0008_06c2, 0x0008_06d1];
    let models = [
        0x4e, 0x55, 0x5e, 0x6a, 0x6c, 0x7e, 0x8c, 0x8d, 0x8e, 0x9e, 0xa5, 0xa6, 0xa7,
    ];
    let listed = models.map(|model| leaf1(6, model));
    for signature in tiger_lake.into_iter().chain(listed) {
        let without = cpu(signature, 0);
        assert_eq!(without.gaps(WITH_IBRS), affected, "{signature:#x}");
        assert_eq!(cpu(signature, GDS_CTRL).gaps(WITH_IBRS), NONE);
        assert_eq!(cpu(signature, GDS_NO).gaps(WITH_IBRS), NONE);
        let without_avx = Enumerated {
            leaf1_ecx: !AVX & !HYPERVISOR,
            ..without
        };
        assert!(!without_avx.gaps(WITH_IBRS).gds, "gathers need AVX");
        let amd = Enumerated {
            leaf1_ecx: AVX,
            leaf1_eax: signature,
            ..amd_cpu(6)
        };
        assert!(!amd.gds(), "AMD's family 6");
    }
    // The other lines that hv starts on, Alder Lake's and Raptor Lake's, and the models beside
    // Tiger Lake's and with its low digit.
    for model in [0x97, 0x9a, 0xb7, 0xbf, 0x8b, 0x8f, 0x0c, 0xac] {
        assert_eq!(cpu(leaf1(6, model), 0).gaps(WITH_IBRS), NONE, "{model:#x}");
    }
    // Another family's model 8CH.
    assert_eq!(cpu(leaf1(0x13, 0x8c), 0).gaps(WITH_IBRS), NONE);
}

#[test]
fn an_amd_cpu_lacks_what_its_microcode_doesnt_enumerate() {
    assert!(amd_cpu(0x17).gaps(NO_IBRS).branch_target);
    assert!(!amd_cpu(0x17).gaps(WITH_IBRS).branch_target);
    let auto = Enumerated {
        leaf8000_0021_eax: AMD_AUTO_IBRS,
        auto_ibrs_set: true,
        ..amd_cpu(0x19)
    };
    assert!(!auto.gaps(NO_IBRS).branch_target, "Automatic IBRS");
    let dropped = Enumerated {
        auto_ibrs_set: false,
        ..auto
    };
    assert!(
        dropped.gaps(NO_IBRS).branch_target && !dropped.gaps(WITH_IBRS).branch_target,
        "where an outer hypervisor drops AIBRSE, only IBRS in hv's value protects hv"
    );
    assert!(
        amd_cpu(0x17).gaps(WITH_IBRS).lfence,
        "DE_CFG's LFENCE_SERIALIZE didn't read back set"
    );
    let fenced = Enumerated {
        lfence_set: true,
        ..amd_cpu(0x17)
    };
    assert!(!fenced.gaps(WITH_IBRS).lfence);
    let always = Enumerated {
        leaf8000_0021_eax: AMD_LFENCE_SERIALIZING,
        ..amd_cpu(0x19)
    };
    assert!(!always.gaps(WITH_IBRS).lfence, "LFENCE always serializes");
    assert!(!INTEL.gaps(WITH_IBRS).lfence, "Intel's LFENCE serializes");
    let no_ibpb = Enumerated {
        leaf8000_0008_ebx: AMD_IBRS,
        ..amd_cpu(0x17)
    }
    .gaps(WITH_IBRS);
    assert!(
        no_ibpb.ibpb && !no_ibpb.ibpb_brtype,
        "the missing IBPB is the gap"
    );
    let leaf7_only = Enumerated {
        leaf7_edx: IBRS_IBPB,
        leaf8000_0008_ebx: AMD_IBRS,
        ..amd_cpu(0x17)
    };
    assert!(
        !leaf7_only.choose().ibpb,
        "hv writes no IA32_PRED_CMD that AMD's leaf doesn't announce"
    );
    assert!(
        leaf7_only.gaps(WITH_IBRS).ibpb,
        "and names the missing IBPB"
    );
    assert!(
        !amd_cpu(0x17).gaps(WITH_IBRS).ibpb_brtype,
        "family 17h's IBPB drops the predicted types of branches"
    );
    // AMD's SRSO paper lists Zen 1's and Zen 2's models but 90h and 91h, which then need the bit,
    // as do the models past either listed range.
    for (model, listed) in [
        (0x71, true),
        (0x7f, true),
        (0x80, false),
        (0x90, false),
        (0x91, false),
        (0xa0, true),
        (0xaf, true),
        (0xb0, false),
    ] {
        let zen2 = Enumerated {
            leaf1_eax: leaf1(0x17, model),
            ..amd_cpu(0x17)
        };
        assert_eq!(
            zen2.gaps(WITH_IBRS).ibpb_brtype,
            !listed,
            "model {model:#x}"
        );
        let enumerated = Enumerated {
            leaf8000_0021_eax: AMD_IBPB_BRTYPE,
            ..zen2
        };
        assert!(!enumerated.gaps(WITH_IBRS).ibpb_brtype, "model {model:#x}");
    }
    let zen3 = amd_cpu(0x19);
    assert!(
        zen3.gaps(WITH_IBRS).ibpb_brtype,
        "SRSO, without IBPB_BRTYPE or SBPB"
    );
    for (eax, sbpb, why) in [
        (0, true, "SBPB's microcode"),
        (AMD_IBPB_BRTYPE, false, "IBPB_BRTYPE"),
        (AMD_SRSO_NO, false, "no SRSO"),
    ] {
        let e = Enumerated {
            leaf8000_0021_eax: eax,
            sbpb,
            ..zen3
        };
        assert!(!e.gaps(WITH_IBRS).ibpb_brtype, "{why}");
    }
    let reduced = Enumerated {
        leaf8000_0021_eax: AMD_SRSO_MSR_FIX,
        ..zen3
    };
    assert!(
        reduced.gaps(WITH_IBRS).ibpb_brtype,
        "BpSpecReduce keeps a child's training from hv, not from the next partition"
    );
    let g = zen3.gaps(WITH_IBRS);
    assert!(g.tsa_unknown && !g.tsa, "family 19h doesn't say");
    let unaffected = Enumerated {
        leaf8000_0021_ecx: AMD_TSA_SQ_L1_NO,
        ..zen3
    };
    assert!(!unaffected.gaps(WITH_IBRS).tsa_unknown);
    let zen5 = Enumerated {
        leaf1_eax: leaf1(0x1a, 0x11),
        ..amd_cpu(0x1a)
    };
    let g = zen5.gaps(WITH_IBRS);
    assert!(g.tsa && !g.tsa_unknown, "TSA, without VERW_CLEAR");
    // SBPB shows AMD's microcode for IBPB only on family 19h: 1Ah needs IBPB_BRTYPE.
    assert!(g.ibpb_brtype, "SRSO, without IBPB_BRTYPE");
    let sbpb = Enumerated { sbpb: true, ..zen5 };
    assert!(sbpb.gaps(WITH_IBRS).ibpb_brtype, "SBPB on family 1Ah");
    let fixed = Enumerated {
        leaf8000_0021_eax: AMD_VERW_CLEAR,
        ..zen5
    };
    assert!(!fixed.gaps(WITH_IBRS).tsa);
    let g = amd_cpu(0x17).gaps(WITH_IBRS);
    assert!(!g.l1tf && !g.mds && !g.mmio && !g.rfds, "Intel's flushes");
}

#[test]
fn under_eraps_only_an_ibpb_with_ibpb_ret_clears_the_return_predictions() {
    let zen5 = Enumerated {
        leaf1_eax: leaf1(0x1a, 0x11),
        leaf8000_0021_eax: AMD_ERAPS | AMD_SRSO_NO,
        ..amd_cpu(0x1a)
    };
    assert!(
        zen5.gaps(WITH_IBRS).ibpb_ret,
        "a child's return addresses reach the next partition, SRSO or not"
    );
    let cases = [
        (AMD_EBX | AMD_IBPB_RET, AMD_ERAPS, "IBPB_RET"),
        (AMD_EBX, 0, "the RSB fill, without ERAPS"),
        (AMD_EBX & !AMD_IBPB, AMD_ERAPS, "no IBPB, which is the gap"),
    ];
    for (ebx, eax, why) in cases {
        let e = Enumerated {
            leaf8000_0008_ebx: ebx,
            leaf8000_0021_eax: eax,
            ..zen5
        };
        assert!(!e.gaps(WITH_IBRS).ibpb_ret, "{why}");
    }
    let intel = Enumerated {
        leaf7_edx: LEAF7,
        leaf8000_0021_eax: AMD_ERAPS,
        ..INTEL
    };
    assert!(!intel.gaps(WITH_IBRS).ibpb_ret, "AMD's leaf");
}

#[test]
fn branch_type_confusion_leaves_a_residual_where_children_run() {
    let zen2 = Enumerated {
        leaf1_eax: leaf1(0x17, 0x31),
        ..amd_cpu(0x17)
    };
    assert!(zen2.btc_window(), "Zen 2, without BTC_NO");
    let btc_no = Enumerated {
        leaf8000_0008_ebx: AMD_EBX | AMD_BTC_NO,
        ..zen2
    };
    assert!(!btc_no.btc_window(), "BTC_NO");
    assert!(!amd_cpu(0x19).btc_window(), "family 19h");
    // A Zen 1 runs no children on bare metal, but does under a hypervisor.
    let zen1 = Enumerated {
        leaf1_eax: leaf1(0x17, 0x01),
        ..amd_cpu(0x17)
    };
    assert!(!zen1.btc_window(), "below v0's floor");
    let nested = Enumerated {
        leaf1_ecx: HYPERVISOR,
        ..zen1
    };
    assert!(nested.btc_window(), "under a hypervisor");
    let zen5 = Enumerated {
        leaf1_ecx: HYPERVISOR,
        ..amd_cpu(0x1a)
    };
    assert!(zen5.btc_window(), "family 1Ah, nested, without BTC_NO");
    assert!(!INTEL.btc_window(), "AMD's");
}

#[test]
fn srso_leaves_a_residual_at_the_ibpb_under_eraps() {
    let zen5 = Enumerated {
        leaf1_eax: leaf1(0x1a, 0x11),
        leaf8000_0021_eax: AMD_ERAPS | AMD_SRSO_MSR_FIX,
        ..amd_cpu(0x1a)
    };
    assert!(zen5.srso_window(), "BpSpecReduce didn't read back");
    let reduced = Enumerated {
        bp_spec_reduce_set: true,
        ..zen5
    };
    assert!(!reduced.srso_window(), "BpSpecReduce shields hv");
    let cases = [
        (
            AMD_SRSO_MSR_FIX,
            AMD_EBX,
            "without ERAPS, the fill drops the push",
        ),
        (AMD_ERAPS | AMD_SRSO_NO, AMD_EBX, "SRSO_NO"),
        (AMD_ERAPS, AMD_EBX & !AMD_IBPB, "no IBPB, which is the gap"),
    ];
    for (eax, ebx, why) in cases {
        let e = Enumerated {
            leaf8000_0021_eax: eax,
            leaf8000_0008_ebx: ebx,
            ..zen5
        };
        assert!(!e.srso_window(), "{why}");
    }
    assert!(!INTEL.srso_window(), "AMD's");
}

#[test]
fn hv_probes_sbpb_on_amds_families_19h_and_up() {
    assert!(amd_cpu(0x19).probes_sbpb() && amd_cpu(0x1a).probes_sbpb());
    assert!(!amd_cpu(0x17).probes_sbpb());
    let intel = Enumerated {
        leaf1_eax: leaf1(0x19, 0x21),
        ..INTEL
    };
    assert!(!intel.probes_sbpb());
}
