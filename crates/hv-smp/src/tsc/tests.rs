// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::string::ToString;

use super::{
    PM_TIMER_HZ, Uncalibrated, from_cpuid, from_reference, hpet_hz, pm_timer_elapsed, ticks,
};

#[test]
fn cpuid_gives_the_crystal_ratio_or_the_base_frequency() {
    // An Alder Lake P-core: a 38.4 MHz crystal, and a TSC ratio of 130/2.
    assert_eq!(from_cpuid(2, 130, 38_400_000, 2500), Some(2_496_000_000));
    // No crystal frequency: leaf 0x16's base frequency.
    assert_eq!(from_cpuid(2, 216, 0, 2600), Some(2_600_000_000));
    // No ratio, or no frequency at all.
    assert_eq!(from_cpuid(0, 0, 38_400_000, 2500), None);
    assert_eq!(from_cpuid(2, 130, 0, 0), None);
}

#[test]
fn a_measurement_scales_the_reference_frequency() {
    // 10 ms of the PM timer at 2.5 GHz.
    let hz = from_reference(25_000_000, 35_795, PM_TIMER_HZ).unwrap();
    assert!(hz.abs_diff(2_500_000_000) < 100_000);
    assert_eq!(from_reference(1, 0, PM_TIMER_HZ), None);
    assert_eq!(from_reference(0, 1, PM_TIMER_HZ), None);
    assert_eq!(from_reference(u64::MAX, 1, 2), None);
}

#[test]
fn hpet_periods_give_frequencies() {
    // The classic 14.31818 MHz HPET, rounded down.
    assert_eq!(hpet_hz(69_841_279), Some(14_318_179));
    assert_eq!(hpet_hz(0), None);
    assert_eq!(hpet_hz(100_000_001), None);
}

#[test]
fn pm_timer_reads_wrap_around() {
    assert_eq!(pm_timer_elapsed(10, 25, false), 15);
    assert_eq!(pm_timer_elapsed(0xff_fff0, 0x10, false), 0x20);
    // A 24-bit counter ignores the upper byte.
    assert_eq!(pm_timer_elapsed(0xab00_0005, 0x0000_0007, false), 2);
    assert_eq!(pm_timer_elapsed(0xffff_fff0, 0x10, true), 0x20);
}

#[test]
fn durations_convert_to_ticks() {
    assert_eq!(ticks(2_500_000_000, 10_000), 25_000_000);
    assert_eq!(ticks(3_000_000_000, 200), 600_000);
    assert_eq!(ticks(u64::MAX, u64::MAX), u64::MAX);
}

/// The line that hv logs when it can't calibrate the TSC, which the bare-metal probe predicts.
#[test]
fn says_that_hv_cant_calibrate_the_tsc() {
    assert_eq!(Uncalibrated.to_string(), "no way to calibrate the TSC");
}
