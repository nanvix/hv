// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the calibration functions compute, in unbounded integers.

use vstd::prelude::*;

use super::{HPET_MAX_PERIOD_FS, Reported};

verus! {

/// What CPUID leaves 0x15 and 0x16 say of the TSC's frequency.
pub open spec fn reported(
    denominator: u32,
    numerator: u32,
    crystal_hz: u32,
    base_mhz: u32,
) -> Reported {
    if denominator == 0 || numerator == 0 {
        Reported::Nothing
    } else if crystal_hz != 0 {
        let hz = (crystal_hz as int) * (numerator as int) / (denominator as int);
        if hz != 0 {
            Reported::Exact(hz as u64)
        } else {
            Reported::Nothing
        }
    } else if base_mhz != 0 {
        Reported::Nominal(((base_mhz as int) * 1_000_000) as u64)
    } else {
        Reported::Nothing
    }
}

/// Whether the frequency `measured` is within 1% of `nominal`.
pub open spec fn agrees(measured: u64, nominal: u64) -> bool {
    &&& 100 * (measured - nominal) <= nominal
    &&& 100 * (nominal - measured) <= nominal
}

/// The TSC frequency in Hz that a measurement against a reference timer implies.
pub open spec fn measured_frequency(
    tsc_ticks: u64,
    reference_ticks: u64,
    reference_hz: u64,
) -> Option<u64> {
    if reference_ticks == 0 {
        None
    } else {
        let hz = (tsc_ticks as int) * (reference_hz as int) / (reference_ticks as int);
        if 0 < hz <= u64::MAX {
            Some(hz as u64)
        } else {
            None
        }
    }
}

/// The frequency in Hz of an HPET with a counter period of `period_fs` femtoseconds.
pub open spec fn hpet_frequency(period_fs: u32) -> Option<u64> {
    if 0 < period_fs <= HPET_MAX_PERIOD_FS {
        Some((1_000_000_000_000_000int / period_fs as int) as u64)
    } else {
        None
    }
}

/// The ticks that a counter of `modulus` values advanced from `start` to `end`, provided that it
/// advanced by strictly less than `modulus`.
pub open spec fn counter_ticks(start: int, end: int, modulus: int) -> int {
    (end % modulus - start % modulus) % modulus
}

/// The TSC ticks in `microseconds` at `hz`, rounded down, and at most `u64::MAX`.
pub open spec fn duration_ticks(hz: u64, microseconds: u64) -> u64 {
    let ticks = (hz as int) * (microseconds as int) / 1_000_000;
    if ticks <= u64::MAX {
        ticks as u64
    } else {
        u64::MAX
    }
}

} // verus!
