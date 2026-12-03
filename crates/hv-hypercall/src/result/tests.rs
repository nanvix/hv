// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::hypercall::{CallResult, Control, Status};

use super::value;

#[test]
fn packs_the_status_and_the_reps() {
    assert_eq!(value(Status::INSUFFICIENT_MEMORY, 7), 0x0000_0007_0000_000b);
    assert_eq!(value(Status::SUCCESS, 0), 0);
    assert_eq!(
        value(Status::ACCESS_DENIED, Control::MAX_REPS),
        0x0000_0fff_0000_0006
    );
}

#[test]
fn matches_hv_abi() {
    for status in [
        Status::SUCCESS,
        Status::INVALID_HYPERCALL_CODE,
        Status::INVALID_PARAMETER,
        Status::UNKNOWN_REGISTER_NAME,
    ] {
        for reps in [0, 1, 509, Control::MAX_REPS] {
            assert_eq!(
                value(status, reps),
                CallResult::new(status, reps).unwrap().0
            );
        }
    }
}
