// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

#[test]
fn control_fields_round_trip() {
    let control = Control::rep(CallCode(0x0103), 509).unwrap();
    assert_eq!(control.0, 0x0000_01fd_0000_0103);
    assert_eq!(
        (control.code(), control.rep_count(), control.rep_start()),
        (CallCode(0x0103), 509, 0)
    );
    assert!(!control.is_fast() && Control::fast(CallCode(0x0203)).is_fast());
    assert_eq!(
        Control(control.0 | 100 << Control::REP_START_SHIFT).rep_start(),
        100
    );
    assert_eq!(Control::rep(CallCode(0x0101), Control::MAX_REPS + 1), None);
}

#[test]
fn reserved_bits_are_the_ones_outside_the_fields() {
    assert_eq!(Control::RESERVED, 0xf000_f000_fffe_0000);
}

#[test]
fn result_fields_round_trip() {
    let result = CallResult::new(Status::INSUFFICIENT_MEMORY, 7).unwrap();
    assert_eq!(result.0, 0x0000_0007_0000_000b);
    assert_eq!(
        (result.status(), result.reps_completed()),
        (Status::INSUFFICIENT_MEMORY, 7)
    );
    assert_eq!(
        CallResult::new(Status::SUCCESS, Control::MAX_REPS + 1),
        None
    );
    assert_eq!(CallCode(0x0502).class(), 5);
}
