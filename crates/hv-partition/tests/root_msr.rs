// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's MSR policy: the table's shape, what it says about the MSRs that matter, and what the
//! handlers do.

use hv_partition::root::msr::{self, AMD, Config, Env, Kind, Outcome, TABLE, Vendor};

/// hv switches IA32_SPEC_CTRL, as wherever the CPUs have it, and where it doesn't; both on bare
/// metal, where hv doesn't make the root's x2APIC TPR writes. The CPUs take no IA32_DEBUGCTL bit
/// but LBR and BTF.
const SWITCHED: Config = Config {
    spec_ctrl: true,
    forward_tpr: false,
    vendor: Vendor::Intel,
    debugctl: 0x3,
};
const UNSWITCHED: Config = Config {
    spec_ctrl: false,
    ..SWITCHED
};

/// The same on AMD's processors.
const AMD_SWITCHED: Config = Config {
    vendor: Vendor::Amd,
    ..SWITCHED
};

fn kind(msr: u32, write: bool) -> Kind {
    msr::kind(msr, write, &SWITCHED)
}

fn exits(msr: u32, write: bool) -> bool {
    msr::exits(msr, write, &SWITCHED)
}

fn handle(msr: u32, value: Option<u64>, env: &Env) -> Outcome {
    msr::handle(msr, value, env, &SWITCHED)
}

/// What hv does with an access whose row says `k`, where hv switches IA32_SPEC_CTRL and doesn't
/// make the root's x2APIC TPR writes.
fn resolved(k: Kind) -> Kind {
    if k == Kind::SpecCtrl || k == Kind::Tpr {
        Kind::Native
    } else {
        k
    }
}

#[test]
fn table_is_sorted_and_disjoint() {
    for (first, last, ..) in TABLE {
        assert!(first <= last, "{first:#x}");
    }
    for pair in TABLE.windows(2) {
        assert!(pair[0].1 < pair[1].0, "{:#x}", pair[1].0);
    }
}

#[test]
fn every_range_decides_its_msrs() {
    for (first, last, read, write) in TABLE {
        let (read, write) = (resolved(read), resolved(write));
        for msr in [first, last, first + (last - first) / 2] {
            assert_eq!(
                (kind(msr, false), kind(msr, true)),
                (read, write),
                "{msr:#x}"
            );
            assert_eq!(exits(msr, false), read != Kind::Native, "{msr:#x}");
            assert_eq!(exits(msr, true), write != Kind::Native, "{msr:#x}");
        }
    }
}

#[test]
fn ia32_spec_ctrl_is_native_only_where_hv_switches_it() {
    for write in [false, true] {
        assert_eq!(msr::kind(0x48, write, &SWITCHED), Kind::Native);
        assert!(!msr::exits(0x48, write, &SWITCHED));
        assert_eq!(msr::kind(0x48, write, &UNSWITCHED), Kind::Gp);
        assert!(msr::exits(0x48, write, &UNSWITCHED));
        assert!(
            !msr::exits(0x49, write, &UNSWITCHED),
            "IA32_PRED_CMD stays native"
        );
    }
    let env = Env {
        feature_control: 0,
        arch_capabilities: 0,
        core_capabilities: None,
        misc_enable: 0,
        apic_base: 0,
        xss: None,
    };
    assert_eq!(msr::handle(0x48, None, &env, &UNSWITCHED), Outcome::Gp);
    assert_eq!(msr::handle(0x48, Some(1), &env, &UNSWITCHED), Outcome::Gp);
}

#[test]
fn unlisted_msrs_are_denied() {
    for msr in [
        0x0, 0x6, 0x11, 0x9b, 0x480, 0x493, 0x560, 0x570, 0x600, 0x3f1, 0x1d0, 0x17d0,
    ] {
        assert_eq!(
            (kind(msr, false), kind(msr, true)),
            (Kind::Gp, Kind::Gp),
            "{msr:#x}"
        );
    }
    for msr in [
        0x2000,
        0x4000_0000,
        0xc000_0000,
        0xc000_0104,
        0xc001_0000,
        u32::MAX,
    ] {
        assert!(exits(msr, false) && exits(msr, true), "{msr:#x}");
    }
}

/// The root owns the PMU that IA32_PERF_CAPABILITIES describes, top-down metrics included.
#[test]
fn performance_monitoring_is_native() {
    for msr in [0xc1, 0x186, 0x309, 0x30c, 0x329, 0x345, 0x38f] {
        assert_eq!(
            (kind(msr, false), kind(msr, true)),
            (Kind::Native, Kind::Native),
            "{msr:#x}"
        );
    }
}

#[test]
fn virtualized_msrs_reach_their_handlers() {
    let cases = [
        (0x1b, Kind::Native, Kind::ApicBase),
        (0x3a, Kind::FeatureControl, Kind::Gp),
        (0x79, Kind::Native, Kind::MicrocodeUpdate),
        (0xbd, Kind::XapicDisableStatus, Kind::Gp),
        (0xfe, Kind::Mtrr, Kind::Gp),
        (0x10a, Kind::ArchCapabilities, Kind::Gp),
        (0x1d9, Kind::Native, Kind::DebugCtl),
        (0x20f, Kind::Mtrr, Kind::Mtrr),
        (0x2ff, Kind::Mtrr, Kind::Mtrr),
        (0x830, Kind::Native, Kind::Icr),
        (0x982, Kind::Native, Kind::Gp),
        (0x983, Kind::Native, Kind::Gp),
        (0x984, Kind::Native, Kind::Gp),
        (0xda0, Kind::Native, Kind::Xss),
    ];
    for (msr, read, write) in cases {
        assert_eq!(
            (kind(msr, false), kind(msr, true)),
            (read, write),
            "{msr:#x}"
        );
    }
}

/// A CPU under nested VMX (docs/nested-probe.md): IA32_FEATURE_CONTROL locked with VMX outside
/// SMX, no IA32_ARCH_CAPABILITIES or IA32_CORE_CAPABILITIES of its own, a typical IA32_MISC_ENABLE
/// (fast strings, automatic thermal control, performance monitoring without BTS or PEBS, Enhanced
/// SpeedStep, MONITOR, and xTPR messages off), the BSP's x2APIC at FEE0_0000H, and CET states in
/// IA32_XSS.
const NESTED: Env = Env {
    feature_control: 0x5,
    arch_capabilities: 0,
    core_capabilities: None,
    misc_enable: 0x85_1889,
    apic_base: 0xfee0_0d00,
    xss: Some(0x1800),
};

#[test]
fn feature_control_and_the_x2apic_lock() {
    assert_eq!(handle(0x3a, None, &NESTED), Outcome::Value(0x1));
    let all = Env {
        feature_control: !0,
        ..NESTED
    };
    assert_eq!(handle(0x3a, None, &all), Outcome::Value(!0x6_ff06));
    assert_eq!(handle(0x10a, None, &NESTED), Outcome::Value(1 << 21));
    assert_eq!(handle(0xbd, None, &NESTED), Outcome::Value(1));
    for msr in [0x3a, 0x10a, 0xbd] {
        assert_eq!(handle(msr, Some(0), &NESTED), Outcome::Gp, "{msr:#x}");
    }
}

/// The capability MSRs don't enumerate MSRs that the root can't use.
#[test]
fn capabilities_hide_denied_msrs() {
    let all = Env {
        arch_capabilities: !0,
        core_capabilities: Some(!0),
        ..NESTED
    };
    assert_eq!(
        handle(0x10a, None, &all),
        Outcome::Value(!0x8000_0001_00c1_0e00)
    );
    assert_eq!(handle(0xcf, None, &all), Outcome::Value(!0x47));
    assert_eq!(handle(0xcf, None, &NESTED), Outcome::Gp);
    assert_eq!(handle(0xcf, Some(0), &all), Outcome::Gp);
}

/// IA32_MISC_ENABLE takes any write that keeps MONITOR, Limit CPUID Maxval, and XD Bit Disable.
#[test]
fn misc_enable_keeps_what_hv_depends_on() {
    let boot = NESTED.misc_enable;
    assert_eq!(handle(0x1a0, Some(boot), &NESTED), Outcome::WriteMsr(boot));
    assert_eq!(
        handle(0x1a0, Some(boot & !1), &NESTED),
        Outcome::WriteMsr(boot & !1)
    );
    assert_eq!(
        handle(0x1a0, Some(boot | 1 << 38), &NESTED),
        Outcome::WriteMsr(boot | 1 << 38)
    );
    for bit in [18, 22, 34] {
        let flipped = boot ^ 1 << bit;
        assert_eq!(
            handle(0x1a0, Some(flipped), &NESTED),
            Outcome::Gp,
            "bit {bit}"
        );
    }
}

#[test]
fn apic_base_writes_keep_the_x2apic_in_place() {
    assert_eq!(handle(0x1b, Some(0xfee0_0d00), &NESTED), Outcome::Done);
    assert_eq!(handle(0x1b, Some(0xfee0_0c00), &NESTED), Outcome::Done);
    for leave in [0xfee0_0900, 0xfee0_0100, 0xfec0_0d00, 0x1_fee0_0d00] {
        assert_eq!(
            handle(0x1b, Some(leave), &NESTED),
            Outcome::Gp,
            "{leave:#x}"
        );
    }
}

#[test]
fn microcode_debugctl_and_xss() {
    assert_eq!(handle(0x79, Some(0x1234_5000), &NESTED), Outcome::Done);
    assert_eq!(handle(0x1d9, Some(0x3), &NESTED), Outcome::DebugCtl(0x3));
    for bits in [0x4, 0x40, 0x80, 0x800, 0x4000] {
        assert_eq!(handle(0x1d9, Some(bits), &NESTED), Outcome::Gp, "{bits:#x}");
    }
    assert_eq!(
        handle(0xda0, Some(0x800), &NESTED),
        Outcome::WriteMsr(0x800)
    );
    assert_eq!(handle(0xda0, Some(0x100), &NESTED), Outcome::Gp);
}

/// Where every CPU takes them, the root may set the two freezes that Linux does: FREEZE_WHILE_SMM
/// on each CPU as it starts (4000H), and FREEZE_LBRS_ON_PMI with LBR to sample branches (801H, and
/// 4801H on top of the first). Where one doesn't, that write raises #GP, as it would there.
#[test]
fn debugctl_takes_the_freezes_that_every_cpu_takes() {
    for (debugctl, taken) in [
        (0x3, [false, false, false]),
        (0x803, [false, true, false]),
        (0x4003, [true, false, false]),
        (0x4803, [true, true, true]),
    ] {
        let config = Config {
            debugctl,
            ..SWITCHED
        };
        for (value, taken) in [0x4000, 0x801, 0x4801].into_iter().zip(taken) {
            let outcome = if taken {
                Outcome::DebugCtl(value)
            } else {
                Outcome::Gp
            };
            assert_eq!(
                msr::handle(0x1d9, Some(value), &NESTED, &config),
                outcome,
                "{value:#x} where the CPUs take {debugctl:#x}"
            );
        }
    }
    // Whatever else the CPUs take, the root may set nothing more: on AMD's, BTF alone.
    for (config, allowed) in [(SWITCHED, 0x4803_u64), (AMD_SWITCHED, 0x2)] {
        let config = Config {
            debugctl: !0,
            ..config
        };
        for bit in 0..64 {
            let outcome = msr::handle(0x1d9, Some(1 << bit), &NESTED, &config);
            let taken = outcome == Outcome::DebugCtl(1 << bit);
            assert_eq!(taken, allowed >> bit & 1 != 0, "bit {bit}");
            assert!(taken || outcome == Outcome::Gp, "bit {bit}");
        }
    }
}

/// Without XSAVES in the root's view, IA32_XSS doesn't exist for it, even when written with no
/// states; with XSAVES but no supervisor states, it takes zero only.
#[test]
fn xss_without_states() {
    let absent = Env {
        xss: None,
        ..NESTED
    };
    assert_eq!(handle(0xda0, Some(0), &absent), Outcome::Gp);
    let empty = Env {
        xss: Some(0),
        ..NESTED
    };
    assert_eq!(handle(0xda0, Some(0), &empty), Outcome::WriteMsr(0));
    assert_eq!(handle(0xda0, Some(0x800), &empty), Outcome::Gp);
}

#[test]
fn mtrrs_icr_and_denied_msrs() {
    assert_eq!(handle(0x2ff, None, &NESTED), Outcome::Mtrr);
    assert_eq!(handle(0x200, Some(6), &NESTED), Outcome::Mtrr);
    assert_eq!(handle(0x830, Some(0xc4500), &NESTED), Outcome::Icr);
    for msr in [0x480, 0x570, 0x600, 0x982, 0x984] {
        assert_eq!(handle(msr, Some(0), &NESTED), Outcome::Gp, "{msr:#x}");
    }
    assert_eq!(handle(0x480, None, &NESTED), Outcome::Gp);
}

#[test]
fn amd_table_is_sorted_and_decides_its_msrs() {
    for pair in AMD.windows(2) {
        assert!(
            pair[0].0 <= pair[0].1 && pair[0].1 < pair[1].0,
            "{:#x}",
            pair[1].0
        );
    }
    for (first, last, read, write) in AMD {
        let (read, write) = (resolved(read), resolved(write));
        for msr in [first, last, first + (last - first) / 2] {
            let kinds = (
                msr::kind(msr, false, &AMD_SWITCHED),
                msr::kind(msr, true, &AMD_SWITCHED),
            );
            assert_eq!(kinds, (read, write), "{msr:#x}");
        }
    }
}

#[test]
fn each_vendor_denies_the_others_msrs() {
    // Intel's IA32_FEATURE_CONTROL and IA32_MISC_ENABLE on AMD, and AMD's HWCR, SMCA banks, and
    // CPPC on Intel.
    for msr in [0x3a, 0x1a0] {
        assert_eq!(msr::kind(msr, false, &AMD_SWITCHED), Kind::Gp, "{msr:#x}");
    }
    for msr in [0xc001_0015, 0xc000_2001, 0xc001_02b3] {
        assert_eq!(kind(msr, false), Kind::Gp, "{msr:#x}");
    }
}

/// Under SVM, the root's x2APIC is locked as under VMX: AMD's processors have no
/// IA32_ARCH_CAPABILITIES, so the root reads XAPIC_DISABLE alone, IA32_XAPIC_DISABLE_STATUS reads
/// as locked, neither takes a write, and IA32_APIC_BASE keeps x2APIC mode and the APIC in place.
#[test]
fn amd_roots_x2apic_is_locked_as_on_vmx() {
    let env = Env {
        feature_control: 0,
        arch_capabilities: 0,
        core_capabilities: None,
        misc_enable: 0,
        apic_base: 0xfee0_0d00,
        xss: None,
    };
    let handle = |msr: u32, value: Option<u64>| msr::handle(msr, value, &env, &AMD_SWITCHED);
    assert_eq!(handle(0x10a, None), Outcome::Value(1 << 21));
    assert_eq!(handle(0xbd, None), Outcome::Value(1));
    for msr in [0x10a, 0xbd] {
        assert_eq!(handle(msr, Some(0)), Outcome::Gp, "{msr:#x}");
    }
    assert_eq!(handle(0x1b, Some(0xfee0_0c00)), Outcome::Done);
    for leave in [0xfee0_0900, 0xfee0_0100, 0xfec0_0d00] {
        assert_eq!(handle(0x1b, Some(leave)), Outcome::Gp, "{leave:#x}");
    }
}

#[test]
fn amd_handlers() {
    let env = Env {
        feature_control: 0,
        arch_capabilities: 0,
        core_capabilities: None,
        misc_enable: 0,
        apic_base: 0xfee0_0d00,
        xss: None,
    };
    let handle = |msr: u32, value: Option<u64>| msr::handle(msr, value, &env, &AMD_SWITCHED);
    // An SMCA bank's status, and CPPC's request: hv reads and writes them for the root.
    assert_eq!(handle(0xc000_2001, None), Outcome::ReadMsr);
    assert_eq!(
        handle(0xc001_02b3, Some(0x8000_ff00)),
        Outcome::WriteMsr(0x8000_ff00)
    );
    // An event select: any write but one that sets HostOnly, and a counter's value whatever it is.
    assert_eq!(
        handle(0xc001_0202, Some(1 << 40 | 0x76)),
        Outcome::WriteMsr(1 << 40 | 0x76)
    );
    assert_eq!(handle(0xc001_0202, Some(1 << 41 | 0x76)), Outcome::Gp);
    assert_eq!(
        handle(0xc001_0203, Some(1 << 41)),
        Outcome::WriteMsr(1 << 41)
    );
    // HWCR, SYSCFG, NB_CFG, and the microcode loader: reads go through, and writes are dropped.
    assert_eq!(handle(0xc001_0015, None), Outcome::ReadMsr);
    for msr in [0xc001_0010, 0xc001_0015, 0xc001_001f, 0xc001_0020] {
        assert_eq!(handle(msr, Some(1 << 46)), Outcome::Done, "{msr:#x}");
    }
    assert_eq!(handle(0xc001_0020, None), Outcome::Gp);
    // TOP_MEM and RAPL's energy: read-only to the root.
    assert_eq!(handle(0xc001_001a, Some(0)), Outcome::Gp);
    assert_eq!(handle(0xc001_029b, Some(0)), Outcome::Gp);
    // IA32_DEBUGCTL: BTF only, since no control block virtualizes the LBR records.
    assert_eq!(handle(0x1d9, Some(0x2)), Outcome::DebugCtl(0x2));
    assert_eq!(handle(0x1d9, Some(0x1)), Outcome::Gp);
    // DE_CFG, BP_CFG, VM_CR, and VM_HSAVE_PA: not listed, so denied both ways.
    for msr in [0xc001_1029, 0xc001_102e, 0xc001_0114, 0xc001_0117] {
        assert_eq!(handle(msr, None), Outcome::Gp, "{msr:#x}");
        assert_eq!(handle(msr, Some(0)), Outcome::Gp, "{msr:#x}");
    }
}

/// Under another hypervisor but KVM, hv makes an SVM root's x2APIC TPR writes for it on the same
/// CPU (`forward_tpr`), since WHPX's nested SVM never completes the root's own: they exit, and hv
/// writes the root's value. The TPR's reads and every other access stay as they are, and Intel's
/// table, which has no such row, keeps its TPR writes native.
#[test]
fn tpr_writes_exit_only_where_hv_makes_them() {
    let forwarded = Config {
        forward_tpr: true,
        ..AMD_SWITCHED
    };
    assert_eq!(msr::kind(0x808, true, &forwarded), Kind::Forward);
    assert_eq!(
        msr::handle(0x808, Some(0x10), &NESTED, &forwarded),
        Outcome::WriteMsr(0x10)
    );
    assert!(!msr::exits(0x808, true, &AMD_SWITCHED));
    for msr in 0x800..=0x8ff {
        for write in [false, true] {
            if (msr, write) != (0x808, true) {
                assert_eq!(
                    msr::kind(msr, write, &forwarded),
                    msr::kind(msr, write, &AMD_SWITCHED),
                    "{msr:#x}"
                );
            }
        }
    }
    let intel = Config {
        forward_tpr: true,
        ..SWITCHED
    };
    assert!(!msr::exits(0x808, true, &intel));
    // Outside the x2APIC's range, the flag changes nothing either: only AMD's 808h row names `Tpr`.
    for (table, amd) in [(&TABLE[..], false), (&AMD[..], true)] {
        for &(first, last, read, write) in table {
            let tpr_row = amd && (first, last) == (0x808, 0x808);
            assert!(
                read != Kind::Tpr && (write != Kind::Tpr || tpr_row),
                "{first:#x}"
            );
        }
    }
}
