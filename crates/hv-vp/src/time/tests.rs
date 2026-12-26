// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

/// The TSC frequency of OpenVMM's `virt_hv` tests' fake hv, 1 GHz, and the scale that the
/// emulator's `publishes_the_reference_tsc_page` expects of the page at it.
const GHZ: u64 = 1_000_000_000;
const GHZ_SCALE: u64 = u64::MAX / 100;

#[test]
fn the_scale_is_the_emulators() {
    assert_eq!(scale(GHZ), GHZ_SCALE);
    assert_eq!(scale(10_000_001), 0xffff_fe52_80d9_24c8);
    // At 10 MHz, a unit a tick, the scale is 2^64, which the emulator cuts to 64 bits: hv has no
    // fast path 4 there.
    assert_eq!(scale(10_000_000), 0);
    assert_eq!(scale(0), 0);
}

#[test]
fn reference_time_counts_100_ns_units_rounded_down() {
    let scale = scale(GHZ);
    assert_eq!(scaled(0, scale), 0);
    assert_eq!(scaled(100, scale), 0);
    assert_eq!(scaled(101, scale), 1);
    // A second at 1 GHz is a hair under 10^7 units, since the scale rounds down.
    assert_eq!(scaled(GHZ, scale), 9_999_999);
    assert_eq!(scaled(u64::MAX, u64::MAX), u64::MAX - 1);
}

#[test]
fn a_clock_reaches_its_rounded_up_time_at_no_earlier_tsc() {
    // Clocks that tick once every two cycles, and once every five, a hair slower.
    for (scale, tsc, up) in [
        (1 << 63, 40, 20),
        (1 << 63, 41, 21),
        (u64::MAX / 5, 5, 1),
        (u64::MAX / 5, 6, 2),
        (0, 7, 0),
        (u64::MAX, u64::MAX, u64::MAX),
    ] {
        assert_eq!(scaled_up(tsc, scale), up, "{tsc} at {scale}");
        let reached = reached_at(up.into(), scale);
        assert!(scale == 0 || reached.is_none_or(|first| tsc <= first));
    }
}

/// Checks `reached_at` against its definition, at the value that it gives and the one before.
fn check_reached_at(time: u128, scale: u64) {
    match reached_at(time, scale) {
        Some(first) => {
            assert!(
                u128::from(scaled(first, scale)) >= time,
                "{time} at {scale}"
            );
            assert!(
                first == 0 || u128::from(scaled(first - 1, scale)) < time,
                "{time} at {scale}"
            );
        }
        None => assert!(
            u128::from(scaled(u64::MAX, scale)) < time,
            "{time} at {scale}"
        ),
    }
}

#[test]
fn a_time_is_reached_at_the_first_tsc_that_scales_to_it() {
    // 200 MHz at a TSC of 1 GHz: a hair under a tick each 5 cycles, since the scale rounds down.
    let scale = u64::MAX / 5;
    assert_eq!(reached_at(0, scale), Some(0));
    assert_eq!(reached_at(1, scale), Some(6));
    assert_eq!(reached_at(200_000_000, scale), Some(1_000_000_001));
    // The last time that a clock reaches is its scale's predecessor.
    assert_eq!(
        reached_at(u128::from(u64::MAX) - 1, u64::MAX),
        Some(u64::MAX)
    );
    assert_eq!(reached_at(u64::MAX.into(), u64::MAX), None);
    assert_eq!(reached_at(1 << 64, u64::MAX), None);
    assert_eq!(reached_at(u128::MAX, u64::MAX), None);
    assert_eq!(reached_at(1, 1), None);
    assert_eq!(reached_at(1, 2), Some(1 << 63));
    // A clock that stands still is at 0 from the start, and nowhere else.
    assert_eq!(reached_at(0, 0), Some(0));
    assert_eq!(reached_at(1, 0), None);
}

#[test]
fn every_time_is_reached_as_scaled_says() {
    // A linear congruential generator's values, cut to sizes of 1 to 64 bits.
    let mut state = 0x2803_u64;
    let mut step = || {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        state
    };
    let mut next = || {
        let cut = step() >> 58;
        step() >> cut
    };
    for _ in 0..100_000 {
        let scale = next();
        check_reached_at(next().into(), scale);
        for near in [scale.saturating_sub(1), scale, scale.saturating_add(1)] {
            check_reached_at(near.into(), scale);
        }
    }
}

#[test]
fn the_page_sequence_skips_the_invalid_one() {
    assert_eq!(next_sequence(0), 1);
    assert_eq!(next_sequence(1), 2);
    assert_eq!(next_sequence(u32::MAX), 1);
}
