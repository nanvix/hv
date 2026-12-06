// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_vlapic::vlapic::Vlapic;

use super::{Input, Mode, Step, restore, run, switch};

/// In each mode, with a nonzero TPR, the vLAPIC takes the state that it reports, with IRR bit 2
/// as the pending NMI, and refuses another ID; only the disabled state refuses a pending
/// interrupt.
#[test]
fn each_mode_takes_its_own_state_and_refuses_another_id() {
    for mode in [Mode::XApic, Mode::X2Apic, Mode::Disabled] {
        let mut v = Vlapic::power_up(5, true);
        switch(&mut v, mode);
        assert!(v.set_cr8(9));
        assert_eq!(restore(&mut v, false, &[]), Some(false));
        assert_eq!(restore(&mut v, false, &[(21, 4)]), Some(true));
        assert_eq!(restore(&mut v, true, &[]), Some(true));
        assert_eq!(restore(&mut v, true, &[(0, 1)]), None);
        // Vector 51H: IRR dword 2's bit 17.
        let pending = restore(&mut v, false, &[(23, 1 << 17)]);
        assert_eq!(
            pending.is_some(),
            !matches!(mode, Mode::Disabled),
            "{mode:?}"
        );
        assert_eq!(v.cr8(), 9);
    }
}

/// An armed deadline survives a restore that keeps the timer in TSC-deadline mode (the timer
/// entry's bits 18:17 at 10b), and not one that changes the mode.
#[test]
fn a_restore_keeps_the_deadline_only_with_the_timer_mode() {
    let mut v = Vlapic::power_up(1, false);
    assert_eq!(restore(&mut v, false, &[(32, 1 << 18)]), Some(false));
    v.set_tsc_deadline(0x1000);
    assert_eq!(v.armed_deadline(), Some(0x1000));
    assert_eq!(restore(&mut v, false, &[(23, 1 << 17)]), Some(false));
    assert_eq!(v.armed_deadline(), Some(0x1000));
    assert_eq!(restore(&mut v, false, &[(32, 1 << 18)]), Some(false));
    assert_eq!(v.armed_deadline(), None);
}

/// A run goes from each mode to each mode, and restores the state that it finds, with the largest
/// xAPIC ID and with an x2APIC-only one.
#[test]
fn a_run_goes_between_every_pair_of_modes() {
    let modes = [Mode::XApic, Mode::X2Apic, Mode::Disabled];
    for (id, nmi) in [(0xff, false), (0x1234_5678, true)] {
        let steps = modes.iter().flat_map(|&from| {
            modes.iter().flat_map(move |&to| {
                let flips = vec![(21, 4)];
                [
                    Step::Mode(from),
                    Step::Mode(to),
                    Step::Restore { nmi: false, flips },
                ]
            })
        });
        run(Input {
            id,
            bsp: false,
            nmi,
            steps: steps.collect(),
        });
    }
}

/// A guest enables its APIC, takes a level-triggered interrupt and an IPI, raises its TPR, arms
/// the timer, which expires, sends IPIs in both modes, and takes an INIT: the vLAPIC takes each
/// state that it reaches.
#[test]
fn the_vlapic_takes_the_states_that_a_guest_reaches() {
    let steps = || {
        vec![
            // The SVR's enable, with spurious vector FFh, and the LVT's timer entry in
            // TSC-deadline mode, with vector EFh.
            Step::Page(0xf, 0x1ff),
            Step::Page(0x32, 0x4_00ef),
            Step::Fixed(0x51, true),
            Step::Ipi(0x4061, false),
            Step::Dispatch,
            Step::Cr8(3),
            // The TPR's sub-class too, which CR8 doesn't show.
            Step::Page(0x8, 0x3f),
            Step::Deadline(0x1000),
            Step::Expire(0x1000),
            Step::Dispatch,
            // An EOI, LINT0 and LINT1, and self IPIs through the ICR, with vector 62h and with
            // illegal vector 5.
            Step::Page(0xb, 0),
            Step::Lint(false),
            Step::Lint(true),
            Step::Page(0x30, 0x4_4062),
            Step::Page(0x30, 0x4_4005),
            // x2APIC mode's SELF IPI register, and an IPI to x2APIC ID 7.
            Step::Mode(Mode::X2Apic),
            Step::Msr(0x3f, 0x62),
            Step::Msr(0x30, 0x7_0000_00fd),
            Step::Dispatch,
            // The SVR's enable cleared, with the timer's entry unmasked.
            Step::Restore {
                nmi: true,
                flips: vec![(4, 0x100)],
            },
            Step::Init,
            Step::Mode(Mode::Disabled),
            Step::Fixed(0x40, false),
        ]
    };
    for nmi in [false, true] {
        run(Input {
            id: 7,
            bsp: true,
            nmi,
            steps: steps(),
        });
    }
}
