// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_vlapic::vlapic::Vlapic;

use super::{Input, Mode, Step, restore, run, switch};

/// In each mode, the vLAPIC takes the state that it reports, with IRR bit 2 as the pending NMI,
/// and refuses another ID; only the disabled state refuses a pending interrupt.
#[test]
fn each_mode_takes_its_own_state_and_refuses_another_id() {
    for mode in [Mode::XApic, Mode::X2Apic, Mode::Disabled] {
        let mut v = Vlapic::power_up(5, true);
        switch(&mut v, mode);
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
    for id in [0xff, 0x1234_5678] {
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
            steps: steps.collect(),
        });
    }
}
