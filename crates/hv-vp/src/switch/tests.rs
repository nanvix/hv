// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

#[test]
fn a_child_reaches_natively_only_the_msrs_that_a_world_switch_switches() {
    let f = ChildFilter { spec_ctrl: true };
    for msr in [
        IA32_STAR,
        IA32_LSTAR,
        IA32_KERNEL_GS_BASE,
        IA32_TSC_AUX,
        IA32_SPEC_CTRL,
    ] {
        assert!(
            !f.msr_exits(msr, false) && !f.msr_exits(msr, true),
            "{msr:#x}"
        );
    }
    for msr in [0x174, 0xc000_0100, 0xc000_0101, 0x277, 0xc000_0080] {
        assert!(!f.msr_exits(msr, true), "VM transitions switch {msr:#x}");
    }
    assert!(f.msr_exits(IA32_XSS, false) && f.msr_exits(IA32_XSS, true));
    assert!(
        !f.msr_exits(0x1d9, false) && f.msr_exits(0x1d9, true),
        "DEBUGCTL"
    );
    for msr in [0x10, 0x49, 0x1b, 0x830, 0xc80, 0x14ce] {
        assert!(
            f.msr_exits(msr, false) && f.msr_exits(msr, true),
            "{msr:#x}"
        );
    }
    assert!(f.port_exits(0x60) && f.port_exits(0xcf8));
}

#[test]
fn a_childs_ia32_spec_ctrl_accesses_exit_where_hv_doesnt_switch_it() {
    let f = ChildFilter { spec_ctrl: false };
    assert!(f.msr_exits(IA32_SPEC_CTRL, false) && f.msr_exits(IA32_SPEC_CTRL, true));
    let switched = ChildFilter { spec_ctrl: true };
    for msr in [IA32_STAR, IA32_TSC_AUX, 0x174, 0x1d9, IA32_XSS, 0x49] {
        for write in [false, true] {
            assert_eq!(
                f.msr_exits(msr, write),
                switched.msr_exits(msr, write),
                "{msr:#x}, nothing else changes"
            );
        }
    }
}
