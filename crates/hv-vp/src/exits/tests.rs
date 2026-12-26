// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

const PE: u64 = 1 << 0;
const ET: u64 = 1 << 4;
const NE: u64 = 1 << 5;
const NW: u64 = 1 << 29;
const CD: u64 = 1 << 30;
const PG: u64 = 1 << 31;

fn state(cr0: u64) -> CrState {
    CrState {
        cr0,
        cr3: 0,
        cr4: 0x20,
        efer: 0x500,
        cs_l: true,
        tr_16bit: false,
    }
}

#[test]
fn a_cache_disable_lands_in_the_shadow_and_never_in_the_cr0_that_the_child_runs_with() {
    let s = state(PE | ET | NE | PG);
    assert_eq!(
        mov_to_cr0(&s, PE | NE | CD | NW | PG, NE),
        Cr0Write::Set {
            shadow: NE | CD | NW | PG,
            actual: PE | ET | NE | PG,
            efer: 0x500,
            paging: false,
        }
    );
    assert_eq!(
        mov_to_cr0(&s, PE | PG, NE),
        Cr0Write::Set {
            shadow: PG,
            actual: PE | ET | NE | PG,
            efer: 0x500,
            paging: false,
        }
    );
}

#[test]
fn a_backend_that_fixes_no_bit_runs_a_child_with_its_own_ne() {
    // Under SVM, which fixes no bit of CR0, the child runs with NE as it wrote it, as its shadow
    // holds it, while CD and NW still land only in the shadow.
    let s = state(PE | ET | NE | PG);
    assert_eq!(
        mov_to_cr0(&s, PE | CD | NW | PG, 0),
        Cr0Write::Set {
            shadow: CD | NW | PG,
            actual: PE | ET | PG,
            efer: 0x500,
            paging: false,
        }
    );
}

#[test]
fn a_cr0_write_faults_as_the_processor_would() {
    let s = state(PE | ET | NE | PG);
    assert_eq!(
        mov_to_cr0(&s, PE | NW | PG, NE),
        Cr0Write::Gp,
        "NW without CD"
    );
    assert_eq!(
        mov_to_cr0(&s, PE | PG | (1 << 32), NE),
        Cr0Write::Gp,
        "bit 32"
    );
    assert_eq!(
        mov_to_cr0(&s, CD | PE, NE),
        Cr0Write::Gp,
        "PG cleared in 64-bit mode"
    );
    let unpaged = CrState {
        efer: 0,
        cs_l: false,
        ..state(ET | CD | NW)
    };
    assert_eq!(mov_to_cr0(&unpaged, PG, NE), Cr0Write::Gp, "PG without PE");
}

#[test]
fn a_cr0_write_that_changes_pg_switches_paging_as_the_processor_does() {
    // From real mode, with CD and NW set as after RESET: one MOV sets PE and PG and clears both.
    let unpaged = CrState {
        efer: 0,
        cs_l: false,
        cr4: 0,
        ..state(ET | CD | NW)
    };
    assert_eq!(
        mov_to_cr0(&unpaged, PE | PG, NE),
        Cr0Write::Set {
            shadow: PG,
            actual: PE | ET | NE | PG,
            efer: 0,
            paging: true,
        }
    );
    assert_eq!(
        mov_to_cr0(&unpaged, PE | ET, NE),
        Cr0Write::Set {
            shadow: 0,
            actual: PE | ET | NE,
            efer: 0,
            paging: false,
        }
    );
    // With LME and PAE set, PG activates IA-32e mode (LMA); clearing it outside 64-bit mode, here
    // with CD and NW set in the same MOV, deactivates it.
    let protected = CrState {
        efer: 0x100,
        cs_l: false,
        ..state(PE | ET | NE)
    };
    assert_eq!(
        mov_to_cr0(&protected, PE | NE | PG, NE),
        Cr0Write::Set {
            shadow: NE | PG,
            actual: PE | ET | NE | PG,
            efer: 0x500,
            paging: true,
        }
    );
    let compatibility = CrState {
        efer: 0x500,
        cs_l: false,
        ..state(PE | ET | NE | PG)
    };
    assert_eq!(
        mov_to_cr0(&compatibility, PE | CD | NW, NE),
        Cr0Write::Set {
            shadow: CD | NW,
            actual: PE | ET | NE,
            efer: 0x100,
            paging: true,
        }
    );
}

#[test]
fn linux_s_ap_trampoline_switches_to_ia32e_mode_through_hv() {
    // Linux's AP trampoline (arch/x86/realmode/rm/trampoline_64.S), as child-linux-smp's AP runs
    // it after INIT, whose CR0 is CD, NW, and ET: the child runs with ET and NE. Its first MOV
    // sets PE, MP, NE, WP, and AM, and clears CD and NW, from real mode.
    let init = CrState {
        cr0: ET | NE,
        cr3: 0,
        cr4: 0,
        efer: 0,
        cs_l: false,
        tr_16bit: false,
    };
    assert_eq!(
        mov_to_cr0(&init, 0x0005_0033, NE),
        Cr0Write::Set {
            shadow: NE,
            actual: 0x0005_0033,
            efer: 0,
            paging: false,
        }
    );
    // With CR4.PAE (and PSE and PGE), the trampoline's page tables in CR3, and IA32_EFER's LME,
    // NXE, and SCE, its second MOV turns paging on. Its other owned bits match the shadow that the
    // first left, so it exits only because hv owns PG, and hv activates IA-32e mode, in
    // compatibility mode, since its CS isn't 64-bit.
    assert_eq!(0x8005_0033 & OWNED_CR0, PG | NE);
    let protected = CrState {
        cr0: 0x0005_0033,
        cr3: 0x9_c000,
        cr4: 0xb0,
        efer: 0x901,
        cs_l: false,
        tr_16bit: false,
    };
    assert_eq!(
        mov_to_cr0(&protected, 0x8005_0033, NE),
        Cr0Write::Set {
            shadow: PG | NE,
            actual: 0x8005_0033,
            efer: 0xd01,
            paging: true,
        }
    );
}

#[test]
fn a_cr4_write_follows_the_cpus_features_and_the_vps_mode() {
    let (pae, mce, la57, vmxe, pcide) = (1 << 5, 1 << 6, 1 << 12, 1 << 13, 1 << 17);
    let write = |s: &CrState, value| mov_to_cr4(s, value, 0x7ff | la57 | pcide, vmxe);
    let legacy = CrState {
        cr4: 0,
        efer: 0,
        cs_l: false,
        ..state(ET)
    };
    let long = state(PE | ET | NE | PG);
    let tagged = CrState {
        cr3: 0x1005,
        ..state(PE | ET | NE | PG)
    };
    for (s, value, why) in [
        (&legacy, 1 << 20, "SMEP, which the CPUs lack"),
        (&legacy, vmxe, "VMXE, which hv hides"),
        (&legacy, pae | pcide, "PCIDE outside IA-32e mode"),
        (&long, mce, "PAE cleared in IA-32e mode"),
        (&long, pae | la57, "LA57 set in IA-32e mode"),
        (&tagged, pae | pcide, "PCIDE set with a PCID in CR3"),
    ] {
        assert_eq!(write(s, value), Cr4Write::Gp, "{why}");
    }
    let keeps = CrState {
        cr4: pae | pcide,
        ..tagged
    };
    for (s, value) in [
        (&legacy, mce | la57),
        (&long, pae | pcide),
        (&keeps, pae | pcide | mce),
    ] {
        // hv keeps MCE and VMXE set, and the child reads its own MCE from the shadow.
        let (shadow, actual) = (value & mce, value | mce | vmxe);
        assert_eq!(write(s, value), Cr4Write::Set { shadow, actual });
    }
}

#[test]
fn a_cr8_write_takes_four_bits() {
    assert_eq!(mov_to_cr8(15), Some(15));
    assert_eq!(mov_to_cr8(16), None);
}

#[test]
fn a_child_enables_only_the_xsave_components_that_its_area_holds() {
    let host = 0x6_02e7;
    assert_eq!(xsetbv(0, 0x7, 0x7, host), Some(0x7));
    assert_eq!(xsetbv(0, 0x7, 0x3, host), None, "AVX beyond the VP's CPUID");
    assert_eq!(xsetbv(0, 0x6_0007, 0x6_0007, host), None, "AMX");
    assert_eq!(xsetbv(0, 0x2e7, 0x2e7, 0x7), None, "beyond the processor");
    assert_eq!(xsetbv(1, 0x3, 0x3, host), None, "XCR1");
    assert_eq!(xsetbv(0, 0x2, 0x3, host), None, "x87 cleared");
}

#[test]
fn hv_loads_only_state_that_the_cpu_takes_and_that_keeps_a_childs_bounds() {
    let (cr0, cr4) = (PE | ET | NE | PG, 0x2020);
    assert!(loadable(1, cr0, cr4, 0x3, 0x7));
    assert!(!loadable(0x7, cr0, cr4, 0x3, 0x7), "XCR0 beyond the CPUID");
    assert!(!loadable(1, cr0 | CD, cr4, 0x3, 0x7), "CD");
    assert!(!loadable(1, cr0, cr4 | (1 << 23), 0x3, 0x7), "CET");
}

#[test]
fn hv_loads_only_msr_values_that_wrmsr_takes() {
    let intel = MsrRules {
        la57: false,
        star_low_reserved: true,
    };
    let msrs = [
        0,
        0xffff_8000_0000_0000,
        0,
        0x4_0700,
        0x7fff_ffff_f000,
        1,
        0,
    ];
    assert!(msrs_loadable(&msrs, intel));
    let mut bad = msrs;
    bad[0] = 0x0023_0010_0000_0000;
    assert!(msrs_loadable(&bad, intel), "STAR's selectors");
    bad[0] = 0x0023_0010_0000_0004;
    assert!(!msrs_loadable(&bad, intel), "STAR's reserved bits 31:0");
    let amd = MsrRules {
        star_low_reserved: false,
        ..intel
    };
    assert!(msrs_loadable(&bad, amd), "AMD's legacy SYSCALL EIP");
    bad = msrs;
    bad[1] = 0x0000_8000_0000_0000;
    assert!(!msrs_loadable(&bad, intel), "LSTAR not canonical");
    bad = msrs;
    bad[3] = 1 << 32;
    assert!(!msrs_loadable(&bad, intel), "FMASK");
    bad = msrs;
    bad[5] = 1 << 32;
    assert!(!msrs_loadable(&bad, intel), "TSC_AUX");
    bad = msrs;
    bad[6] = 1 << 11;
    assert!(!msrs_loadable(&bad, intel), "XSS");
}

#[test]
fn hv_loads_addresses_canonical_for_the_cpus_linear_address_width() {
    let mut msrs = [0, 0x0000_8000_0000_0000, 0, 0, 0, 0, 0];
    let four = MsrRules {
        la57: false,
        star_low_reserved: true,
    };
    let five = MsrRules { la57: true, ..four };
    assert!(!msrs_loadable(&msrs, four), "48 bits");
    assert!(msrs_loadable(&msrs, five), "57 bits");
    msrs[4] = 0xff11_0000_0000_0000;
    assert!(msrs_loadable(&msrs, five), "5-level paging's upper half");
    msrs[2] = 0x0100_0000_0000_0000;
    assert!(!msrs_loadable(&msrs, five), "CSTAR beyond 57 bits");
}

#[test]
fn a_childs_ibpb_runs_in_hv_and_anything_else_at_pred_cmd_faults() {
    assert_eq!(pred_cmd(true, 1, true), PredCmd::Ibpb);
    assert_eq!(pred_cmd(true, 0, true), PredCmd::Nothing);
    assert_eq!(pred_cmd(true, 2, true), PredCmd::Gp, "a reserved bit");
    assert_eq!(pred_cmd(true, 1 << 7, true), PredCmd::Gp, "SBPB, AMD's");
    assert_eq!(pred_cmd(false, 0, true), PredCmd::Gp, "write-only");
    assert_eq!(pred_cmd(true, 1, false), PredCmd::Gp, "no IBPB");
}

#[test]
fn a_childs_debugctl_write_ignores_lbr_and_btf_and_faults_on_any_other_bit() {
    for value in [0, DEBUGCTL_LBR, DEBUGCTL_BTF, DEBUGCTL_LBR | DEBUGCTL_BTF] {
        assert!(write_debugctl(value), "{value:#x} completes");
    }
    assert!(!write_debugctl(1 << 2), "bus-lock detection");
    assert!(!write_debugctl(1 << 7), "the branch trace store");
    assert!(!write_debugctl(DEBUGCTL_BTF | (1 << 63)), "a reserved bit");
}
