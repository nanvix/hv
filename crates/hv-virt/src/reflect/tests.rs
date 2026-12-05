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

#[test]
fn an_exception_combines_with_the_delivery_that_raised_it() {
    let fault = |vector| Injection::Exception {
        vector,
        error_code: Some(0),
    };
    let first = Combined::First { after: None };
    let (gp, pf, ac, df) = (fault(13), fault(14), fault(17), fault(8));
    assert_eq!(combine(None, 17), first);
    // The CVE-2015-5307 loop: a benign exception replaces the one whose delivery raised it.
    assert_eq!(combine(Some(ac), 17), first);
    assert_eq!(combine(Some(gp), 13), Combined::Double);
    assert_eq!(combine(Some(pf), 13), Combined::Double);
    assert_eq!(combine(Some(pf), 14), Combined::Double);
    assert_eq!(combine(Some(gp), 14), first);
    assert_eq!(combine(Some(df), 17), Combined::Shutdown);
    for event in [Injection::Nmi, Injection::Interrupt { vector: 0x30 }] {
        assert_eq!(
            combine(Some(event), 17),
            Combined::First { after: Some(event) }
        );
    }
}

fn info(vector: u8, interrupted: Option<Injection>) -> ExitInfo {
    ExitInfo {
        exit: exception(vector, Some(0), 0),
        insn_len: 0,
        interrupted,
        reason: 0,
    }
}

#[test]
fn hv_returns_a_child_to_the_root_after_an_exception_that_cut_a_delivery_short() {
    let ac = Injection::Exception {
        vector: 17,
        error_code: Some(0),
    };
    let recorded = Recorded {
        rflags: 2 | RFLAGS_RF,
        ..CLEAN
    };
    let inject = |after, to_root| Reflection::Inject {
        now: ac,
        after,
        recorded,
        to_root,
    };
    assert_eq!(
        reflection(info(17, None), CLEAN, false),
        inject(None, false)
    );
    // Each #AC of a CVE-2015-5307 loop interrupts the delivery of the one before.
    assert_eq!(
        reflection(info(17, Some(ac)), CLEAN, false),
        inject(None, true)
    );
    assert_eq!(
        reflection(info(17, Some(ac)), CLEAN, true),
        inject(None, false)
    );
    let nmi = Some(Injection::Nmi);
    assert_eq!(reflection(info(17, nmi), CLEAN, false), inject(nmi, true));
}

#[test]
fn a_double_fault_records_only_a_page_faults_cr2_and_a_fault_in_its_delivery_shuts_down() {
    let pf = Some(Injection::Exception {
        vector: 14,
        error_code: Some(2),
    });
    let before = Recorded {
        cr2: 0x1000,
        ..CLEAN
    };
    let double = |recorded| Reflection::Inject {
        now: Injection::Exception {
            vector: 8,
            error_code: Some(0),
        },
        after: None,
        recorded,
        to_root: true,
    };
    // The CPU loads CR2 with the second page fault's address, though it delivers a double fault.
    assert_eq!(
        reflection(
            ExitInfo {
                exit: exception(14, Some(0), 0xdead_b000),
                ..info(14, pf)
            },
            before,
            false
        ),
        double(Recorded {
            cr2: 0xdead_b000,
            ..before
        })
    );
    // A #GP has no address to load, so the double fault that it makes keeps CR2 as it was.
    assert_eq!(reflection(info(13, pf), before, false), double(before));
    let df = Some(Injection::Exception {
        vector: 8,
        error_code: Some(0),
    });
    assert_eq!(reflection(info(17, df), CLEAN, false), Reflection::Shutdown);
}

#[test]
fn the_roots_machine_check_goes_ahead_of_what_its_failed_entry_planned() {
    let mc = Injection::Exception {
        vector: 18,
        error_code: None,
    };
    let machine_check = |entry, interrupted| ExitInfo {
        exit: Exit::MachineCheck { entry },
        insn_len: 0,
        interrupted,
        reason: if entry { 41 | 1 << 31 } else { 0 },
    };
    let inject = |after| Reflection::Inject {
        now: mc,
        after,
        recorded: CLEAN,
        to_root: false,
    };
    // A machine check fails the entry that would have injected an interrupt: #MC goes first, and
    // the interrupt waits.
    let interrupt = Some(Injection::Interrupt { vector: 0x30 });
    assert_eq!(
        reflection(machine_check(true, interrupt), CLEAN, true),
        inject(interrupt)
    );
    // A planned exception is discarded, as the CPU discards one that a machine check outranks: a
    // double fault whose delivery never began doesn't shut the root down.
    let df = Some(Injection::Exception {
        vector: 8,
        error_code: Some(0),
    });
    assert_eq!(
        reflection(machine_check(true, df), CLEAN, true),
        inject(None)
    );
    // A machine check that a run takes, which SVM's blocks intercept, cuts short the delivery that
    // the exit reports: #MC goes first, an NMI or interrupt waits, and an exception is discarded,
    // since its instruction runs again.
    for interrupted in [interrupt, Some(Injection::Nmi)] {
        assert_eq!(
            reflection(machine_check(false, interrupted), CLEAN, true),
            inject(interrupted)
        );
    }
    let pf = Some(Injection::Exception {
        vector: 14,
        error_code: Some(2),
    });
    assert_eq!(
        reflection(machine_check(false, pf), CLEAN, true),
        inject(None)
    );
    // A machine check during a double fault's delivery shuts the root down.
    assert_eq!(
        reflection(machine_check(false, df), CLEAN, true),
        Reflection::Shutdown
    );
    // So does a second machine check, before or during the first one's #MC.
    for entry in [true, false] {
        assert_eq!(
            reflection(machine_check(entry, Some(mc)), CLEAN, true),
            Reflection::Shutdown
        );
    }
}
