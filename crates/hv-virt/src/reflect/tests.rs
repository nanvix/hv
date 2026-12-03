// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

/// The state of a guest that no debug condition has hit: DR6 at its fixed value, and DR7 with
/// GD set.
const CLEAN: Recorded = Recorded {
    rflags: 2,
    dr6: DR6_ACTIVE_LOW,
    dr7: 0x400 | DR7_GD,
    cr2: 0,
};

fn exception(vector: u8, error_code: Option<u32>, payload: u64) -> Exit {
    Exit::Exception {
        vector,
        error_code,
        payload,
        software: false,
    }
}

#[test]
fn a_debug_exception_records_its_conditions_in_dr6() {
    let bs = 1 << 14;
    let (inject, after) = reflect(exception(1, None, bs), 0, CLEAN);
    assert_eq!(
        inject,
        Injection::Exception {
            vector: 1,
            error_code: None
        }
    );
    assert_eq!(
        after,
        Recorded {
            dr6: 0xffff_4ff0,
            dr7: 0x400,
            ..CLEAN
        }
    );
    // A new breakpoint replaces B0 to B3, and BS stays.
    let (_, after) = reflect(
        exception(1, None, 0b0001),
        0,
        Recorded {
            dr6: 0xffff_4ff2,
            ..CLEAN
        },
    );
    assert_eq!(after.dr6, 0xffff_4ff1);
    // BLD and RTM are active low in DR6.
    let (_, after) = reflect(exception(1, None, (1 << 16) | (1 << 11) | 1), 0, CLEAN);
    assert_eq!(after.dr6, 0xfffe_07f1);
    // A bus lock's report (BLD clear) stays through a later #DB.
    let (_, after) = reflect(
        exception(1, None, bs),
        0,
        Recorded {
            dr6: 0xffff_07f0,
            ..CLEAN
        },
    );
    assert_eq!(after.dr6, 0xffff_47f0);
}

#[test]
fn faults_set_rf_and_a_page_fault_sets_cr2() {
    let (inject, after) = reflect(exception(17, Some(0), 0), 0, CLEAN);
    assert_eq!(
        inject,
        Injection::Exception {
            vector: 17,
            error_code: Some(0)
        }
    );
    assert_eq!(
        after,
        Recorded {
            rflags: 2 | RFLAGS_RF,
            ..CLEAN
        }
    );
    let (_, after) = reflect(exception(14, Some(2), 0xdead_b000), 0, CLEAN);
    assert_eq!((after.rflags, after.cr2), (2 | RFLAGS_RF, 0xdead_b000));
}

#[test]
fn software_exceptions_return_past_their_instruction() {
    let int1 = Exit::Exception {
        vector: 1,
        error_code: None,
        payload: 0,
        software: true,
    };
    let (inject, after) = reflect(int1, 1, CLEAN);
    assert_eq!(
        inject,
        Injection::Software {
            vector: 1,
            insn_len: 1,
            exception: true
        }
    );
    assert_eq!(
        after,
        Recorded {
            dr7: 0x400,
            ..CLEAN
        }
    );
    let int3 = Exit::Exception {
        vector: 3,
        error_code: None,
        payload: 0,
        software: true,
    };
    assert_eq!(reflect(int3, 1, CLEAN).1, CLEAN);
}
