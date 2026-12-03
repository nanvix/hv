// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! TSC calibration (docs/PLAN.md §9.4): CPUID leaves 0x15 and 0x16 where they give the TSC's
//! frequency, else a measurement against the ACPI PM timer, else against the HPET. The arithmetic
//! is `hv_smp::tsc`'s; this module reads the counters, and times waits with the frequency.

use core::ptr;
use core::sync::atomic::{AtomicU64, Ordering};

use hv_acpi::fadt::{self, Fadt};
use hv_acpi::gas;
use hv_acpi::hpet::Hpet;
use hv_intrinsics::{cpu, port};
use hv_smp::tsc::{PM_TIMER_HZ, from_cpuid, from_reference, hpet_hz, pm_timer_elapsed, ticks};

/// How long a measurement lasts, in microseconds.
const MEASUREMENT_US: u64 = 10_000;

/// The TSC ticks after which a reference timer that hasn't advanced enough counts as broken: a
/// few seconds at the TSC rates of current processors.
const MEASUREMENT_LIMIT_TICKS: u64 = 1 << 34;

/// How many times a sample reads the reference timer.
const SAMPLE_READS: usize = 8;

/// The HPET's registers (HPET specification §2.3): the general capabilities, whose upper half is
/// the counter's period in femtoseconds and whose bit 13 says that the counter has 64 bits; the
/// general configuration, whose bit 0 enables the counter; and the main counter, the last register
/// that calibration touches.
const HPET_CAPABILITIES: u64 = 0x00;
const HPET_COUNTER_64: u64 = 1 << 13;
const HPET_CONFIGURATION: u64 = 0x10;
const HPET_ENABLE: u64 = 1 << 0;
const HPET_COUNTER: u64 = 0xf0;
const HPET_END: u64 = HPET_COUNTER + 8;

/// Where a TSC frequency comes from.
#[derive(Clone, Copy, Debug)]
pub enum Source {
    Cpuid,
    PmTimer,
    Hpet,
}

/// The TSC's frequency in Hz, once calibrated.
static HZ: AtomicU64 = AtomicU64::new(0);

/// The TSC's frequency in Hz, from CPUID or measured against the PM timer that `fadt` describes or
/// the HPET that `hpet` describes, and where it came from. The HPET's registers must lie on the
/// entry identity map, which ends at `identity_end`. [`wait`] and [`delay`] use the frequency from
/// then on.
pub fn calibrate(
    fadt: Option<&Fadt>,
    hpet: Option<&Hpet>,
    identity_end: u64,
) -> Option<(u64, Source)> {
    let (hz, source) = cpuid()
        .map(|hz| (hz, Source::Cpuid))
        .or_else(|| Some((measure_pm_timer(pm_timer(fadt?)?)?, Source::PmTimer)))
        .or_else(|| {
            let registers = hpet_registers(hpet?, identity_end)?;
            Some((measure_hpet(registers)?, Source::Hpet))
        })?;
    HZ.store(hz, Ordering::Relaxed);
    Some((hz, source))
}

/// The TSC's frequency in Hz, once calibrated (`calibrate`), else 0.
pub fn hz() -> u64 {
    HZ.load(Ordering::Relaxed)
}

/// Waits until `done` holds, for at most `microseconds`. Returns whether `done` held.
pub fn wait(microseconds: u64, mut done: impl FnMut() -> bool) -> bool {
    let limit = ticks(HZ.load(Ordering::Relaxed), microseconds);
    let start = cpu::read_tsc();
    loop {
        if done() {
            return true;
        }
        if cpu::read_tsc().wrapping_sub(start) >= limit {
            return false;
        }
        cpu::pause();
    }
}

/// Waits for `microseconds`.
pub fn delay(microseconds: u64) {
    wait(microseconds, || false);
}

/// The frequency that CPUID leaves 0x15 and 0x16 give, if they exist and give one.
fn cpuid() -> Option<u64> {
    let max = cpu::cpuid(0, 0).eax;
    if max < 0x15 {
        return None;
    }
    let ratio = cpu::cpuid(0x15, 0);
    let base_mhz = if max >= 0x16 {
        cpu::cpuid(0x16, 0).eax
    } else {
        0
    };
    from_cpuid(ratio.eax, ratio.ebx, ratio.ecx, base_mhz)
}

/// The PM timer's I/O port, and whether its counter has 32 bits, if the FADT describes one.
fn pm_timer(fadt: &Fadt) -> Option<(u16, bool)> {
    if fadt.flags & fadt::HW_REDUCED_ACPI != 0 {
        return None;
    }
    let extended = fadt.flags & fadt::TMR_VAL_EXT != 0;
    let port = match fadt.x_pm_tmr_blk {
        Some(block) if block.address != 0 => {
            if block.space_id != gas::SYSTEM_IO {
                return None;
            }
            block.address
        }
        _ if fadt.pm_tmr_len == 4 => u64::from(fadt.pm_tmr_blk),
        _ => 0,
    };
    let port = u16::try_from(port).ok().filter(|&port| port != 0)?;
    Some((port, extended))
}

/// Measures the TSC against the PM timer at `port`, whose counter has 32 bits if `extended`.
fn measure_pm_timer((port, extended): (u16, bool)) -> Option<u64> {
    // SAFETY: the FADT names the port as the PM timer's, whose reads have no side effect.
    let read = || u64::from(unsafe { port::read_u32(port) });
    let elapsed =
        |start: u64, now: u64| u64::from(pm_timer_elapsed(start as u32, now as u32, extended));
    measure(read, elapsed, PM_TIMER_HZ)
}

/// The address of the HPET's registers that `hpet` describes, if they're in memory, 64-bit
/// aligned, and on the entry identity map, which ends at `identity_end`.
fn hpet_registers(hpet: &Hpet, identity_end: u64) -> Option<u64> {
    let base = hpet.base_address;
    let end = base.address.checked_add(HPET_END)?;
    (base.space_id == gas::SYSTEM_MEMORY
        && base.address != 0
        && base.address.is_multiple_of(8)
        && end <= identity_end)
        .then_some(base.address)
}

/// Measures the TSC against the HPET whose registers are at `base`, enabling its counter if
/// needed.
fn measure_hpet(base: u64) -> Option<u64> {
    // SAFETY: the HPET table names the registers, which are aligned and on the entry identity map,
    // and only calibration uses them while hv boots.
    let register = |offset| unsafe { ptr::read_volatile((base + offset) as *const u64) };
    let capabilities = register(HPET_CAPABILITIES);
    let hz = hpet_hz((capabilities >> 32) as u32)?;
    let mask = if capabilities & HPET_COUNTER_64 != 0 {
        u64::MAX
    } else {
        u64::from(u32::MAX)
    };
    let configuration = register(HPET_CONFIGURATION);
    if configuration & HPET_ENABLE == 0 {
        // SAFETY: as above; enabling the main counter only starts it.
        unsafe {
            ptr::write_volatile(
                (base + HPET_CONFIGURATION) as *mut u64,
                configuration | HPET_ENABLE,
            )
        };
    }
    let elapsed = |start: u64, now: u64| now.wrapping_sub(start) & mask;
    measure(|| register(HPET_COUNTER), elapsed, hz)
}

/// Measures the TSC against a reference timer that `read` reads and that counts `hz` ticks a
/// second, where `elapsed(start, now)` is how far it advanced from `start` to `now`.
fn measure(read: impl Fn() -> u64, elapsed: impl Fn(u64, u64) -> u64, hz: u64) -> Option<u64> {
    let target = hz * MEASUREMENT_US / 1_000_000;
    let (start, tsc_start) = sample(&read);
    while elapsed(start, read()) < target {
        if cpu::read_tsc_ordered().wrapping_sub(tsc_start) > MEASUREMENT_LIMIT_TICKS {
            return None;
        }
    }
    let (end, tsc_end) = sample(&read);
    from_reference(tsc_end.wrapping_sub(tsc_start), elapsed(start, end), hz)
}

/// A reading of the timer that `read` reads, with the TSC at that moment. Of [`SAMPLE_READS`]
/// timer reads, each between two TSC reads in program order, the one with the closest pair counts,
/// and the TSC is the middle of that pair: one slow read, such as a VM exit that the host
/// delays, doesn't skew the measurement.
fn sample(read: impl Fn() -> u64) -> (u64, u64) {
    let mut best = (0, 0, u64::MAX);
    for _ in 0..SAMPLE_READS {
        let before = cpu::read_tsc_ordered();
        let count = read();
        let width = cpu::read_tsc_ordered().wrapping_sub(before);
        if width < best.2 {
            best = (count, before.wrapping_add(width / 2), width);
        }
    }
    (best.0, best.1)
}
