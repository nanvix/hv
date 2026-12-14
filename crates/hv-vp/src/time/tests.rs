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
fn the_page_sequence_skips_the_invalid_one() {
    assert_eq!(next_sequence(0), 1);
    assert_eq!(next_sequence(1), 2);
    assert_eq!(next_sequence(u32::MAX), 1);
}
