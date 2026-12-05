// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::caps::discover;
use crate::fixtures::NPT;

/// Every mitigation, with hv's IA32_SPEC_CTRL `spec_ctrl`, and hv's data selector.
fn all(spec_ctrl: Option<u64>) -> Mitigations {
    Mitigations {
        spec_ctrl,
        clear_divider: true,
        verw: true,
        fill_rsb: true,
        ibpb: true,
        verw_selector: 0x10,
    }
}

/// A processor with mitigations `m`, as `Cpu::set_mitigations` leaves it.
fn cpu(m: Mitigations) -> Cpu {
    Cpu {
        caps: discover(&NPT).unwrap(),
        hsave: 0x1000,
        mitigations: m,
    }
}

#[test]
fn a_childs_run_gets_every_mitigation_and_the_roots_only_the_spec_ctrl_switch() {
    let cpu = cpu(all(Some(0x1)));
    let child = cpu.switch(true, 0x4);
    assert_eq!(
        (child.guest_spec_ctrl, child.host_spec_ctrl, child.spec_ctrl),
        (0x4, 0x1, true)
    );
    assert!(child.clear_divider && child.verw && child.fill_rsb && child.ibpb);
    assert_eq!(child.verw_selector, 0x10);
    let root = cpu.switch(false, 0x4);
    assert_eq!(
        (root.guest_spec_ctrl, root.host_spec_ctrl, root.spec_ctrl),
        (0x4, 0x1, true)
    );
    assert!(!(root.clear_divider || root.verw || root.fill_rsb || root.ibpb));
}

#[test]
fn without_hvs_spec_ctrl_no_run_switches_it() {
    let s = cpu(all(None)).switch(true, 0x4);
    assert_eq!((s.host_spec_ctrl, s.spec_ctrl), (0, false));
    assert!(s.clear_divider && s.verw && s.fill_rsb && s.ibpb);
}

#[test]
fn where_the_cpu_moves_spec_ctrl_the_trampoline_still_rewrites_hvs_value() {
    // GuestSpecCtrl (Fn8000_000A_EDX[20]).
    let raw = Raw {
        cpuid_8000000a_edx: NPT.cpuid_8000000a_edx | (1 << 20),
        ..NPT
    };
    let cpu = Cpu {
        caps: discover(&raw).unwrap(),
        hsave: 0x1000,
        mitigations: all(Some(0x1)),
    };
    let s = cpu.switch(true, 0x4);
    assert_eq!(
        (s.guest_spec_ctrl, s.host_spec_ctrl, s.spec_ctrl),
        (0x1, 0x1, true)
    );
}
