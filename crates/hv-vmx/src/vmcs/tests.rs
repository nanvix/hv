// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::caps::{PROC2_ENCLS, PROC2_NATIVE, PROC2_USER_WAIT, Raw, discover};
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
        root_vp: false,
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

#[test]
fn an_entry_takes_only_the_debugctl_bits_that_the_processor_took() {
    for (freezes, supported) in [(0, 0x3), (0x800, 0x803), (0x4000, 0x4003), (0x4800, 0x4803)] {
        let caps = discover(&Raw {
            debugctl_freezes: freezes,
            ..NESTED
        })
        .unwrap();
        let enters = |debugctl| {
            let mut vmcs = real_mode(&caps, &root_choice());
            vmcs.checked.guest.debugctl = debugctl;
            vmcs.check(&caps)
        };
        assert!(enters(supported), "{supported:#x}");
        for bit in 0..64 {
            let taken = supported >> bit & 1 != 0;
            assert_eq!(enters(1 << bit), taken, "{supported:#x}, bit {bit}");
        }
    }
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

#[test]
fn an_entry_takes_the_processors_controls_and_the_blocks_choices() {
    let caps = discover(&NESTED).unwrap();
    let mut c = controls(&caps, &root_choice());
    // The block chose external-interrupt exiting and the interrupt window, and CR8-load exiting
    // without CR8-store exiting; another processor's controls left a TSC multiplier and a
    // CR3-target value behind.
    c.pin |= 1;
    c.proc1 |= 0x8_0004;
    c.tsc_multiplier = 3;
    c.cr3_target_count = 1;
    let a = adopt(&caps, &c, 0x20_0000, 7, true);
    assert_eq!((a.pin & 0x29, a.proc1 & 4), (0x29, 4));
    // CR8 exits go together, as hv-virt's CR8 intercept does.
    assert_eq!(a.proc1 & 0x18_0000, 0);
    // What the processor forces on comes back: nested VMX forces HLT, MWAIT, and MONITOR exiting.
    assert_eq!(a.proc1 & 0x2000_0480, 0x2000_0480);
    assert_eq!((a.tsc_multiplier, a.cr3_target_count), (0, 0));
    assert_eq!((a.eptp, a.vpid), (0x20_001e, 7));
    assert_eq!(
        (a.io_bitmap_a, a.io_bitmap_b, a.msr_bitmap),
        (c.io_bitmap_a, c.io_bitmap_b, c.msr_bitmap)
    );
    let checked = Checked {
        controls: a,
        host: host(),
        guest: real_mode_guest(&caps, 0x8000, 0),
    };
    assert!(Vmcs::new(0x0040_0000, checked, unchecked()).check(&caps));
    // A nested root that isn't page-aligned, or a tag beyond the VPIDs, gives no EPT or VPID, so
    // the entry fails the checks.
    let a = adopt(&caps, &c, 0x20_0800, 0x1_0000, true);
    assert_eq!((a.eptp, a.vpid), (0, 0));
}

#[test]
fn every_guests_encls_exits_where_the_processor_allows_it() {
    let allows = discover(&Raw {
        procbased2: NESTED.procbased2 | PROC2_ENCLS << 32,
        ..NESTED
    })
    .unwrap();
    // Nested VMX under QEMU/WHPX doesn't allow ENCLS exiting.
    let lacks = discover(&NESTED).unwrap();
    // ENCLS exiting in a VMCS's own controls, and in an entry's.
    let encls = |caps: &Caps, root_vp: bool| {
        let choice = Choice {
            root_vp,
            ..root_choice()
        };
        let c = controls(caps, &choice);
        let a = adopt(caps, &c, 0x20_0000, 1, root_vp);
        [c.proc2, a.proc2].map(|proc2| u64::from(proc2) & PROC2_ENCLS)
    };
    for root_vp in [true, false] {
        assert_eq!(encls(&allows, root_vp), [PROC2_ENCLS; 2]);
        assert_eq!(encls(&lacks, root_vp), [0; 2]);
    }
    assert!(real_mode(&allows, &root_choice()).check(&allows));
}
