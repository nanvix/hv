// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! TSC calibration: the TSC's frequency from CPUID, or from a measurement against a reference
//! timer, and conversions from time to TSC ticks.
//!
//! CPUID leaf 0x15 gives the TSC's ratio to the core crystal clock and, on most processors, the
//! crystal's frequency. Where it doesn't give both, hv measures the TSC against the ACPI PM timer
//! or the HPET, whose frequencies are known. Where it leaves out only the crystal's frequency, leaf
//! 0x16's base frequency is near the TSC's, but it's nominal, in whole MHz, and up to 0.8% off. So
//! hv checks the measurement by it, and takes it only where no measurement passes, as Linux does.
//! The arithmetic is exact, in 128 bits where products can exceed 64, and every function is total.

use core::fmt;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The ACPI PM timer's frequency (ACPI 6.5 §4.8.3.3).
pub const PM_TIMER_HZ: u64 = 3_579_545;

/// The longest HPET counter period that the HPET specification allows (§2.3.4), in femtoseconds.
pub const HPET_MAX_PERIOD_FS: u32 = 100_000_000;

/// What CPUID says of the TSC's frequency, in Hz.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reported {
    /// The TSC's frequency: leaf 0x15 gives the crystal's, and the TSC's ratio to it.
    Exact(u64),
    /// A frequency near the TSC's, leaf 0x16's base frequency: leaf 0x15 gives only the ratio.
    Nominal(u64),
    /// Nothing that hv uses.
    Nothing,
}

/// What CPUID says of the TSC's frequency. `denominator`, `numerator`, and `crystal_hz` are leaf
/// 0x15's EAX, EBX, and ECX, and `base_mhz` is leaf 0x16's EAX. Leaf 0x15 must give the ratio (EAX
/// and EBX nonzero): leaf 0x16's base frequency counts only where leaf 0x15 leaves the crystal's
/// frequency out. The caller passes zeros for a leaf above CPUID's maximum leaf, whose registers
/// hold another leaf's values.
pub fn from_cpuid(denominator: u32, numerator: u32, crystal_hz: u32, base_mhz: u32) -> (r: Reported)
    ensures
        r == spec::reported(denominator, numerator, crystal_hz, base_mhz),
{
    if denominator == 0 || numerator == 0 {
        Reported::Nothing
    } else if crystal_hz != 0 {
        proof {
            proofs::lemma_product_u64(crystal_hz, numerator);
        }
        let hz = crystal_hz as u64 * numerator as u64 / denominator as u64;
        if hz != 0 {
            Reported::Exact(hz)
        } else {
            Reported::Nothing
        }
    } else if base_mhz != 0 {
        Reported::Nominal(base_mhz as u64 * 1_000_000)
    } else {
        Reported::Nothing
    }
}

/// Whether `measured` is within 1% of the nominal frequency `nominal`. Beyond that, Linux distrusts
/// the measurement too.
pub fn agrees(measured: u64, nominal: u64) -> (r: bool)
    ensures
        r == spec::agrees(measured, nominal),
{
    let bound = nominal / 100;
    nominal - bound <= measured && measured - bound <= nominal
}

/// The TSC frequency in Hz, from `tsc_ticks` TSC ticks that elapsed while a reference timer of
/// `reference_hz` counted `reference_ticks`.
pub fn from_reference(tsc_ticks: u64, reference_ticks: u64, reference_hz: u64) -> (hz: Option<u64>)
    ensures
        hz == spec::measured_frequency(tsc_ticks, reference_ticks, reference_hz),
{
    if reference_ticks == 0 {
        return None;
    }
    proof {
        proofs::lemma_product_u128(tsc_ticks, reference_hz);
    }
    let hz = tsc_ticks as u128 * reference_hz as u128 / reference_ticks as u128;
    if 0 < hz && hz <= u64::MAX as u128 {
        Some(hz as u64)
    } else {
        None
    }
}

/// The frequency in Hz of an HPET whose counter ticks every `period_fs` femtoseconds.
pub fn hpet_hz(period_fs: u32) -> (hz: Option<u64>)
    ensures
        hz == spec::hpet_frequency(period_fs),
{
    if 0 < period_fs && period_fs <= HPET_MAX_PERIOD_FS {
        Some(1_000_000_000_000_000 / period_fs as u64)
    } else {
        None
    }
}

/// The PM timer ticks from reading `start` to reading `end`, provided that strictly less than one
/// full counter period passed between the readings: a full period reads as zero ticks. The counter
/// has 32 bits if `extended`, else 24 (the FADT's TMR_VAL_EXT).
pub fn pm_timer_elapsed(start: u32, end: u32, extended: bool) -> (ticks: u32)
    ensures
        ticks == spec::counter_ticks(
            start as int,
            end as int,
            if extended {
                0x1_0000_0000
            } else {
                0x100_0000
            },
        ),
{
    let modulus: u64 = if extended {
        0x1_0000_0000
    } else {
        0x100_0000
    };
    let start = start as u64 % modulus;
    let end = end as u64 % modulus;
    if end >= start {
        (end - start) as u32
    } else {
        (modulus - start + end) as u32
    }
}

/// The TSC ticks in `microseconds` at `hz`, rounded down, and at most `u64::MAX`.
pub fn ticks(hz: u64, microseconds: u64) -> (ticks: u64)
    ensures
        ticks == spec::duration_ticks(hz, microseconds),
{
    proof {
        proofs::lemma_product_u128(hz, microseconds);
    }
    let ticks = hz as u128 * microseconds as u128 / 1_000_000;
    if ticks <= u64::MAX as u128 {
        ticks as u64
    } else {
        u64::MAX
    }
}

/// hv has no way to calibrate the TSC: CPUID gives no frequency, and neither the PM timer nor the
/// HPET gives a measurement. hv refuses to start.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Uncalibrated;

/// The line that hv logs, which the bare-metal probe's predictions must match. Verus has no model
/// of `core::fmt`, so it skips this (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for Uncalibrated {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("no way to calibrate the TSC")
    }
}

} // verus!
