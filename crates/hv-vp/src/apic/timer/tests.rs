// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::{Ghost, Tracked};
use vstd::rwlock::RwLock;

use super::{armed_deadline, rearms, reported};
use crate::apic::{Local, LocalCell, LocalPred};

/// A slot's lock that holds `local`.
fn lock(local: Option<Local>) -> RwLock<LocalCell, LocalPred> {
    RwLock::new(
        LocalCell {
            local,
            clock: Tracked::assume_new(),
        },
        Ghost::assume_new(),
    )
}

/// VP 0's APIC side, in x2APIC mode and software-enabled.
fn x2apic() -> Local {
    let mut l = Local::power_up(0);
    assert!(l.vlapic.set_apic_base(0xfee0_0d00, 39));
    assert!(l.vlapic.wrmsr(0x80f, 0x1ff).is_some());
    l
}

#[test]
fn the_run_page_reports_the_deadline_in_the_roots_tsc() {
    // No timer armed.
    assert_eq!(reported(None, 5000, 100), 0);
    // The guest's TSC, 5100, is 900 cycles short of the deadline.
    assert_eq!(reported(Some(6000), 5000, 100), 5900);
    // The guest's TSC has reached the deadline.
    assert_eq!(reported(Some(5100), 5000, 100), 1);
    // The guest's TSC wraps: the root's 10 plus an offset of -20 is 9 cycles short of 2^64 - 1.
    assert_eq!(reported(Some(u64::MAX), 10, 20u64.wrapping_neg()), 19);
    // The guest's TSC wraps the other way, so the deadline lies beyond the root TSC's reach.
    assert_eq!(reported(Some(1000), u64::MAX - 5, 10), u64::MAX);
}

#[test]
fn hv_returns_for_a_deadline_that_hvdrvs_timer_would_miss() {
    // No deadline, whatever hvdrv armed.
    assert!(!rearms(0, 0));
    assert!(!rearms(0, 7000));
    // hvdrv armed nothing, or later than the deadline.
    assert!(rearms(5900, 0));
    assert!(rearms(5900, 7000));
    // hvdrv armed the deadline, or earlier: its timer fires in time.
    assert!(!rearms(5900, 5900));
    assert!(!rearms(5900, 5000));
    // A deadline beyond the TSC's reach, which hvdrv takes as armed with no timer.
    assert!(rearms(u64::MAX, 0));
    assert!(!rearms(u64::MAX, u64::MAX));
}

#[test]
fn the_hold_reads_the_armed_deadline() {
    assert_eq!(armed_deadline(&lock(None)), None);
    // Outside TSC-deadline mode, IA32_TSC_DEADLINE arms nothing.
    let mut l = x2apic();
    l.vlapic.set_tsc_deadline(1000);
    assert_eq!(armed_deadline(&lock(Some(l))), None);
    // TSC-deadline mode, with vector 60H, armed at 1000.
    let mut l = x2apic();
    assert!(l.vlapic.wrmsr(0x832, 0x4_0060).is_some());
    l.vlapic.set_tsc_deadline(1000);
    assert_eq!(armed_deadline(&lock(Some(l))), Some(1000));
}
