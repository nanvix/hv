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
        mov_to_cr0(&s, PE | NE | CD | NW | PG),
        Cr0Write::Set {
            shadow: NE | CD | NW,
            actual: PE | ET | NE | PG,
            efer: 0x500,
            paging: false,
        }
    );
    assert_eq!(
        mov_to_cr0(&s, PE | PG),
        Cr0Write::Set {
            shadow: 0,
            actual: PE | ET | NE | PG,
            efer: 0x500,
            paging: false,
        }
    );
}

#[test]
fn a_cr0_write_faults_as_the_processor_would() {
    let s = state(PE | ET | NE | PG);
    assert_eq!(mov_to_cr0(&s, PE | NW | PG), Cr0Write::Gp, "NW without CD");
    assert_eq!(mov_to_cr0(&s, PE | PG | (1 << 32)), Cr0Write::Gp, "bit 32");
    assert_eq!(
        mov_to_cr0(&s, CD | PE),
        Cr0Write::Gp,
        "PG cleared in 64-bit mode"
    );
    let unpaged = CrState {
        efer: 0,
        cs_l: false,
        ..state(ET | CD | NW)
    };
    assert_eq!(mov_to_cr0(&unpaged, PG), Cr0Write::Gp, "PG without PE");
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
        mov_to_cr0(&unpaged, PE | PG),
        Cr0Write::Set {
            shadow: 0,
            actual: PE | ET | NE | PG,
            efer: 0,
            paging: true,
        }
    );
    assert_eq!(
        mov_to_cr0(&unpaged, PE | ET),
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
        mov_to_cr0(&protected, PE | NE | PG),
        Cr0Write::Set {
            shadow: NE,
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
        mov_to_cr0(&compatibility, PE | CD | NW),
        Cr0Write::Set {
            shadow: CD | NW,
            actual: PE | ET | NE,
            efer: 0x100,
            paging: true,
        }
    );
}

#[test]
fn cr4_and_cr8_writes() {
    assert!(mov_to_cr4(1 << 13) && mov_to_cr4(1 << 32) && !mov_to_cr4(0x20));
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
    let msrs = [
        0,
        0xffff_8000_0000_0000,
        0,
        0x4_0700,
        0x7fff_ffff_f000,
        1,
        0,
    ];
    let (cr0, cr4) = (PE | ET | NE | PG, 0x2020);
    assert!(loadable(1, &msrs, cr0, cr4, 0x3, 0x7, false));
    assert!(
        !loadable(0x7, &msrs, cr0, cr4, 0x3, 0x7, false),
        "XCR0 beyond the CPUID"
    );
    assert!(!loadable(1, &msrs, cr0 | CD, cr4, 0x3, 0x7, false), "CD");
    assert!(
        !loadable(1, &msrs, cr0, cr4 | (1 << 23), 0x3, 0x7, false),
        "CET"
    );
    let mut bad = msrs;
    bad[0] = 0x0023_0010_0000_0000;
    assert!(
        loadable(1, &bad, cr0, cr4, 0x3, 0x7, false),
        "STAR's selectors"
    );
    bad[0] = 0x0023_0010_0000_0004;
    assert!(
        !loadable(1, &bad, cr0, cr4, 0x3, 0x7, false),
        "STAR's reserved bits 31:0"
    );
    bad = msrs;
    bad[1] = 0x0000_8000_0000_0000;
    assert!(
        !loadable(1, &bad, cr0, cr4, 0x3, 0x7, false),
        "LSTAR not canonical"
    );
    bad = msrs;
    bad[5] = 1 << 32;
    assert!(!loadable(1, &bad, cr0, cr4, 0x3, 0x7, false), "TSC_AUX");
    bad = msrs;
    bad[6] = 1 << 11;
    assert!(!loadable(1, &bad, cr0, cr4, 0x3, 0x7, false), "XSS");
}

#[test]
fn hv_loads_addresses_canonical_for_the_cpus_linear_address_width() {
    let mut msrs = [0, 0x0000_8000_0000_0000, 0, 0, 0, 0, 0];
    let (cr0, cr4) = (PE | ET | NE | PG, 0x1020);
    assert!(!loadable(1, &msrs, cr0, cr4, 0x3, 0x7, false), "48 bits");
    assert!(loadable(1, &msrs, cr0, cr4, 0x3, 0x7, true), "57 bits");
    msrs[4] = 0xff11_0000_0000_0000;
    assert!(
        loadable(1, &msrs, cr0, cr4, 0x3, 0x7, true),
        "5-level paging's upper half"
    );
    msrs[2] = 0x0100_0000_0000_0000;
    assert!(
        !loadable(1, &msrs, cr0, cr4, 0x3, 0x7, true),
        "CSTAR beyond 57 bits"
    );
}

#[test]
fn hv_restores_only_areas_compacted_for_what_a_child_may_enable() {
    let compacted = 0x8000_0000_0000_0003;
    assert!(area_loadable(0x2, compacted, true, 0x1f80, 0x7));
    assert!(
        !area_loadable(0x2, 0x3, true, 0x1f80, 0x7),
        "standard format"
    );
    assert!(
        !area_loadable(0x4, compacted, true, 0x1f80, 0x7),
        "AVX beyond the format"
    );
    assert!(
        !area_loadable(0x2, 0x8000_0000_0004_0003, true, 0x1f80, 0x6_0007),
        "AMX"
    );
    assert!(!area_loadable(0x2, compacted, false, 0x1f80, 0x7), "header");
    assert!(!area_loadable(0x2, compacted, true, 1 << 16, 0x7), "MXCSR");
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
