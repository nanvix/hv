// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_virt::caps::Intercepts;
use hv_virt::event::Injection;

use super::*;

#[test]
fn segments_that_arent_present_are_unusable() {
    assert_eq!(access_rights(0x9b), 0x9b);
    assert_eq!(access_rights(0x82), 0x82);
    assert_eq!(access_rights(0), 0x1_0000);
    assert_eq!(access_rights(0xc093 & !0x80), 0x1_c013);
    assert_eq!(attributes(0x1_c093), 0xc013);
    assert_eq!(attributes(access_rights(0x8b)), 0x8b);
}

#[test]
fn injections_have_the_sdm_layout() {
    let fields = |i| injection_fields(Some(i));
    assert_eq!(injection_fields(None), (0, 0, 0));
    assert_eq!(
        fields(Injection::Interrupt { vector: 0x20 }),
        (0x8000_0020, 0, 0)
    );
    assert_eq!(fields(Injection::Nmi), (0x8000_0202, 0, 0));
    let page_fault = Injection::Exception {
        vector: 14,
        error_code: Some(2),
    };
    assert_eq!(fields(page_fault), (0x8000_0b0e, 2, 0));
    let invalid_opcode = Injection::Exception {
        vector: 6,
        error_code: None,
    };
    assert_eq!(fields(invalid_opcode), (0x8000_0306, 0, 0));
    let software = |vector, insn_len, exception| Injection::Software {
        vector,
        insn_len,
        exception,
    };
    assert_eq!(fields(software(0x80, 2, false)), (0x8000_0480, 0, 2));
    assert_eq!(fields(software(1, 1, true)), (0x8000_0501, 0, 1));
    assert_eq!(fields(software(3, 1, true)), (0x8000_0603, 0, 1));
}

#[test]
fn a_new_shadow_blocks_by_sti_only_with_interrupts_enabled() {
    assert_eq!(blocking(0, true, true, false), 1);
    assert_eq!(blocking(0, false, true, false), 2);
    assert_eq!(blocking(1, false, true, false), 2);
    assert_eq!(blocking(2, true, true, true), 0xa);
    // A shadow by STI needs IF: without it, the shadow blocks by MOV SS.
    assert_eq!(blocking(1, false, true, false), 2);
    assert_eq!(blocking(0x1b, true, false, false), 0x10);
}

#[test]
fn intercepts_turn_their_controls_on_and_off() {
    let x = Intercepts {
        external_interrupt: false,
        nmi: true,
        hlt: true,
        mwait: false,
        monitor: true,
        pause: false,
        wbinvd: true,
        rdpmc: true,
        cr8: true,
        exceptions: 0,
    };
    // Nested VMX's forced primary controls, with interrupt-window exiting on.
    let (pin, proc1, proc2) = intercept_controls(0x17, 0x2400_65f6, 0xa2, x);
    assert_eq!((pin, proc2), (0x3e, 0xe2));
    assert_eq!(proc1, 0x2418_69f6);
    assert_eq!(window_controls(proc1, false, true), 0x2458_69f2);
}
