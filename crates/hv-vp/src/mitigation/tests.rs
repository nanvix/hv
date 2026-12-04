// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

/// CPUID.0's vendor `name`, as CPUID returns it in EBX, EDX, and ECX.
fn vendor(name: &[u8; 12]) -> [u32; 3] {
    let word = |i: usize| u32::from_le_bytes([name[i], name[i + 1], name[i + 2], name[i + 3]]);
    [word(0), word(4), word(8)]
}

/// CPUID.1:EAX for a CPU of family `family` and model `model`, as AMD and Intel encode them.
fn leaf1(family: u32, model: u32) -> u32 {
    let (base, extended) = if family >= 0xf {
        (0xf, family - 0xf)
    } else {
        (family, 0)
    };
    (extended << 20) | ((model >> 4) << 16) | (base << 8) | ((model & 0xf) << 4)
}

/// An Intel CPU of family 6 that enumerates no mitigation, which the tests complete.
const INTEL: Enumerated = Enumerated {
    vendor: [0x756e_6547, 0x4965_6e69, 0x6c65_746e],
    leaf1_eax: 0x0009_0670,
    leaf7_edx: 0,
    leaf7_2_edx: 0,
    arch_capabilities: 0,
    leaf8000_0008_ebx: 0,
    leaf8000_0021_eax: 0,
    leaf8000_0021_ecx: 0,
};

/// What every CPU here enumerates in CPUID leaf 7: MD_CLEAR, IBRS_IBPB, L1D_FLUSH, and
/// ARCH_CAPABILITIES.
const LEAF7: u32 = MD_CLEAR | IBRS_IBPB | L1D_FLUSH | ARCH_CAPABILITIES;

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
    let amd = Enumerated {
        leaf7_edx: 0,
        leaf7_2_edx: 0,
        arch_capabilities: 0,
        leaf8000_0008_ebx: AMD_EBX,
        ..INTEL
    };
    assert!(amd.choose().ibpb);
    let value = SpecCtrl::shared(&[amd, amd]);
    assert_eq!(
        value.value(),
        Some(0),
        "hv switches IA32_SPEC_CTRL, without IBRS, which needs Intel's enhanced IBRS"
    );
    assert!(value.covers(amd));
    for bit in [AMD_IBRS, AMD_STIBP, AMD_SSBD] {
        let e = Enumerated {
            leaf8000_0008_ebx: bit,
            ..amd
        };
        assert_eq!(
            SpecCtrl::shared(&[e]).value(),
            Some(0),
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
