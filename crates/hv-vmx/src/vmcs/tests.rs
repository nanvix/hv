// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::caps::{PROC2_NATIVE, PROC2_USER_WAIT, discover};
use crate::fixtures::{NESTED, host, root_choice};

fn unchecked() -> Unchecked {
    Unchecked {
        rsp: 0,
        guest_sysenter_cs: 0,
        host_sysenter_cs: 0,
        exception_bitmap: 0,
        pf_error_code_mask: 0,
        pf_error_code_match: 0,
        cr0_mask: 0,
        cr0_read_shadow: 0,
        cr4_mask: 0,
        cr4_read_shadow: 0,
        tsc_offset: 0,
        xss_exiting: 0,
    }
}

/// A real-mode guest at 0x8000 with `choice`'s controls.
fn real_mode(caps: &Caps, choice: &Choice) -> Vmcs {
    let checked = Checked {
        controls: controls(caps, choice),
        host: host(),
        guest: real_mode_guest(caps, 0x8000, 0),
    };
    Vmcs::new(0x0040_0000, checked, unchecked())
}

#[test]
fn a_real_mode_guest_passes_the_checks_under_nesting() {
    let caps = discover(&NESTED).unwrap();
    let vmcs = real_mode(&caps, &root_choice());
    assert!(vmcs.check(&caps));
    assert_eq!(vmcs.checked.controls.proc1 & 0x2000_0480, 0x2000_0480);
    assert_eq!(
        u64::from(vmcs.checked.controls.proc2) & PROC2_NATIVE,
        PROC2_NATIVE
    );
}

#[test]
fn a_child_with_every_exit_passes_the_checks() {
    let caps = discover(&NESTED).unwrap();
    let choice = Choice {
        external_interrupts: true,
        idle_exits: true,
        user_wait: false,
        ..root_choice()
    };
    let vmcs = real_mode(&caps, &choice);
    assert!(vmcs.check(&caps));
    assert_eq!(vmcs.checked.controls.pin & 0x29, 0x29);
    // Nested VMX allows every native-instruction control, and a child's VMCS sets all but user
    // wait and pause.
    assert_eq!(
        u64::from(vmcs.checked.controls.proc2) & PROC2_NATIVE,
        PROC2_NATIVE & !PROC2_USER_WAIT
    );
}

type Change = fn(&mut Vmcs);

#[test]
fn what_nested_vmx_lacks_fails_the_checks() {
    let caps = discover(&NESTED).unwrap();
    let cases: [Change; 7] = [
        |v| v.checked.guest.activity = 3,
        |v| v.checked.controls.pin |= 1 << 6,
        |v| v.checked.controls.proc1 &= !(1 << 7),
        |v| v.checked.controls.eptp &= !0x7,
        |v| v.checked.controls.proc2 |= 1 << 8,
        |v| v.checked.controls.proc2 |= 1 << 14,
        |v| v.checked.guest.cr4 |= 1 << 12,
    ];
    for (i, change) in cases.into_iter().enumerate() {
        let mut vmcs = real_mode(&caps, &root_choice());
        change(&mut vmcs);
        assert!(!vmcs.check(&caps), "case {i}");
    }
}

#[test]
fn invalid_state_fails_the_checks() {
    let caps = discover(&NESTED).unwrap();
    let cases: [Change; 7] = [
        |v| v.checked.guest.cs.access_rights = 0x1_0000,
        |v| v.checked.guest.rflags = 0,
        |v| v.checked.guest.link_pointer = 0,
        |v| v.checked.controls.entry |= 1 << 9,
        |v| v.checked.host.cr4 &= !(1 << 5),
        |v| v.checked.controls.vpid = 0,
        |v| v.checked.controls.msr_bitmap |= 0x800,
    ];
    for (i, change) in cases.into_iter().enumerate() {
        let mut vmcs = real_mode(&caps, &root_choice());
        change(&mut vmcs);
        assert!(!vmcs.check(&caps), "case {i}");
    }
}
