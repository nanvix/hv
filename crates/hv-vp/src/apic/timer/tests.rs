// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_vlapic::regs::Reg;
use vstd::prelude::{Ghost, Tracked};
use vstd::rwlock::RwLock;

use super::{Now, deadline, floor, rearms, reported};
use crate::apic::access::{Access, Outcome, apply};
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
fn the_hold_reads_when_the_timer_is_due_next() {
    let now = Now {
        tsc: 900,
        offset: 100,
        floor: 0,
    };
    assert_eq!(deadline(&lock(None), now), 0);
    // Outside TSC-deadline mode, IA32_TSC_DEADLINE arms nothing.
    let mut l = x2apic();
    l.vlapic.set_tsc_deadline(2000);
    assert_eq!(deadline(&lock(Some(l)), now), 0);
    // TSC-deadline mode, with vector 60H, armed at 2000, 1000 cycles ahead in the VP's TSC.
    let mut l = x2apic();
    assert!(l.vlapic.wrmsr(0x832, 0x4_0060).is_some());
    l.vlapic.set_tsc_deadline(2000);
    assert_eq!(deadline(&lock(Some(l)), now), 1900);
}

/// A VP's APIC side whose timer, with LVT entry `entry`, counts from 10, two ticks a step, on a
/// clock that ticks once every two cycles of the root's TSC. So the count ends at a TSC of 40.
fn counting(entry: u64) -> Local {
    let mut l = x2apic();
    l.rate = 1 << 63;
    assert!(l.vlapic.wrmsr(0x832, entry).is_some());
    l.start_count();
    l
}

/// Root TSC `tsc`, with a floor of 100 cycles, in a partition whose TSC offset plays no part.
fn at(tsc: u64) -> Now {
    Now {
        tsc,
        offset: 1 << 40,
        floor: 100,
    }
}

/// Whether the timer of `l` expires at root TSC `tsc`.
fn expires(l: &mut Local, tsc: u64) -> bool {
    l.expire(at(tsc), Ghost::assume_new())
}

#[test]
fn a_periodic_count_expires_at_its_end_and_then_at_the_floor_at_the_earliest() {
    let mut l = counting(0x2_0060);
    assert!(!expires(&mut l, 39));
    assert_eq!(l.vlapic.pending(), None);
    assert!(expires(&mut l, 40));
    assert_eq!(l.vlapic.pending(), Some(0x60));
    // The ends at 80 and 120 come before the floor, and one interrupt stands for both. The guest
    // doesn't take the first, so the timer raises the second with vector 70H.
    assert!(l.vlapic.wrmsr(0x832, 0x2_0070).is_some());
    assert!(!expires(&mut l, 139));
    assert_eq!(l.vlapic.pending(), Some(0x60));
    assert!(expires(&mut l, 140));
    assert_eq!(l.vlapic.pending(), Some(0x70));
    // It came late, but the count kept its pace: with 20 cycles to go, 5 steps are left of this
    // period, which ends at 160, before the floor at 240.
    let left = l.count.read(l.vlapic.registers(), Reg::CurrentCount, 70);
    assert_eq!(left, 5);
    assert!(!expires(&mut l, 239));
    assert!(expires(&mut l, 240));
}

#[test]
fn a_floor_that_ends_between_two_ticks_of_the_clock_holds_until_the_next_one() {
    // The first interrupt comes at 41, between the ticks at 40 and 42, so the floor ends at 141.
    let mut l = counting(0x2_0060);
    assert!(expires(&mut l, 41));
    assert!(!expires(&mut l, 141));
    assert!(expires(&mut l, 142));
    // One that would end past the TSC's 64 bits ends at its last value.
    let mut l = counting(0x2_0060);
    assert!(expires(&mut l, u64::MAX - 50));
    assert!(!expires(&mut l, u64::MAX - 1));
}

#[test]
fn a_one_shot_count_expires_once() {
    let mut l = counting(0x60);
    assert!(!expires(&mut l, 39));
    assert!(expires(&mut l, 1000));
    assert_eq!(l.vlapic.pending(), Some(0x60));
    assert_eq!(l.counts(), [10, 0]);
    assert!(!expires(&mut l, u64::MAX));
}

#[test]
fn a_masked_count_and_one_without_a_clock_never_expire() {
    let mut l = counting(0x3_0060);
    assert!(!expires(&mut l, u64::MAX));
    // A timer without a clock ignores the write that would start its count.
    let mut l = x2apic();
    assert!(l.vlapic.wrmsr(0x832, 0x2_0060).is_some());
    let lock = lock(Some(l));
    let write = apply(
        &lock,
        Tracked::assume_new(),
        Tracked::assume_new(),
        Ghost::assume_new(),
        Access::Write(0x838),
        10,
        39,
        0,
    );
    assert!(matches!(write.0, Outcome::Written(_)));
    let mut side = lock.acquire_write().0.local.unwrap();
    assert!(!expires(&mut side, u64::MAX));
}

#[test]
fn the_floor_is_a_fifth_of_a_millisecond_and_5_ms_under_another_hypervisor() {
    assert_eq!(floor(2_500_000_000, false), 500_000);
    assert_eq!(floor(2_499_999_999, false), 500_000);
    assert_eq!(floor(2_500_000_000, true), 12_500_000);
}

#[test]
fn the_run_page_reports_a_counts_end_as_the_first_tsc_at_which_it_expires() {
    let mut l = counting(0x2_0060);
    assert_eq!([0, 39, 40].map(|tsc| l.deadline(at(tsc))), [40, 40, 1]);
    // After the interrupt at 40, the floor, at 140, comes after the next end, at 80.
    assert!(expires(&mut l, 40));
    assert_eq!([40, 139, 140].map(|tsc| l.deadline(at(tsc))), [140, 140, 1]);
    // A one-shot count that ended has no next one.
    let mut l = counting(0x60);
    assert!(expires(&mut l, 40));
    assert_eq!(l.deadline(at(40)), 0);
    // Nor has a masked count, or one without a clock. A clock too slow to reach the end within the
    // TSC's 64 bits never comes due.
    assert_eq!(counting(0x3_0060).deadline(at(0)), 0);
    for (rate, deadline) in [(0, 0), (1, u64::MAX)] {
        let mut l = counting(0x2_0060);
        l.rate = rate;
        assert_eq!(l.deadline(at(0)), deadline);
    }
}
