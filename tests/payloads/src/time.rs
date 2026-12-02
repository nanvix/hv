// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Time, from the ACPI PM timer: a counter at 3.579545 MHz in an I/O port that the FADT names. The
//! payload waits on it for its delays and timeouts. Under hv, the root owns the chipset's ports, the
//! PM timer's among them (docs/PLAN.md section 4.3).

use core::hint;
use core::sync::atomic::{AtomicU16, AtomicU32, Ordering};

use crate::acpi::{self, Acpi};
use crate::x86;

/// The PM timer's frequency, in Hz.
const FREQUENCY: u64 = 3_579_545;
/// The FADT's PM_TMR_BLK and flags, and the flag for a 32-bit counter (TMR_VAL_EXT).
const PM_TMR_BLK: usize = 76;
const FLAGS: usize = 112;
const TMR_VAL_EXT: u32 = 1 << 8;
/// How many reads in a row may see the same count: far more than one tick takes.
const STUCK: u32 = 1_000_000;

static PORT: AtomicU16 = AtomicU16::new(0);
/// The counter's bits: 24, or 32 with TMR_VAL_EXT.
static MASK: AtomicU32 = AtomicU32::new(0);

/// Finds the PM timer in the FADT, and checks that it counts.
pub fn init(acpi: &Acpi) -> Result<(), &'static str> {
    let fadt = acpi.find(b"FACP").ok_or("the ACPI tables have no FADT")?;
    if !acpi::sums_to_zero(fadt) {
        return Err("the FADT has a bad checksum");
    }
    let field = |offset: usize| {
        let bytes = fadt.get(offset..offset + 4)?;
        Some(u32::from_le_bytes(bytes.try_into().ok()?))
    };
    let port = field(PM_TMR_BLK).filter(|&port| port != 0 && port <= 0xffff);
    let port = port.ok_or("the FADT has no PM timer")?;
    let wide = field(FLAGS).is_some_and(|flags| flags & TMR_VAL_EXT != 0);
    PORT.store(port as u16, Ordering::Relaxed);
    MASK.store(if wide { u32::MAX } else { 0xff_ffff }, Ordering::Relaxed);
    let first = read();
    if wait_for(1_000, || read() != first) {
        Ok(())
    } else {
        Err("the PM timer doesn't count")
    }
}

/// Polls `done` until it holds, for `us` microseconds at most, and returns whether it held. A PM
/// timer that stops counting ends the wait.
pub fn wait_for(us: u64, done: impl Fn() -> bool) -> bool {
    wait(us * FREQUENCY / 1_000_000, done) == End::Done
}

/// Waits `us` microseconds at least. Fails if the PM timer stops counting first, or doesn't count.
pub fn delay(us: u64) -> Result<(), &'static str> {
    // The ticks in `us`, rounded up, and one more: the first read may come at the end of a tick.
    let ticks = (us * FREQUENCY).div_ceil(1_000_000) + 1;
    match wait(ticks, || false) {
        End::Stopped => Err("the PM timer stopped counting"),
        End::Done | End::Elapsed => Ok(()),
    }
}

/// How a wait ended.
#[derive(PartialEq, Eq)]
enum End {
    Done,
    Elapsed,
    Stopped,
}

/// Polls `done` until it holds, until the PM timer has counted `ticks`, or until it stops counting.
fn wait(ticks: u64, done: impl Fn() -> bool) -> End {
    let mask = MASK.load(Ordering::Relaxed);
    let (mut last, mut elapsed, mut still) = (read(), 0, 0);
    loop {
        if done() {
            return End::Done;
        } else if elapsed >= ticks {
            return End::Elapsed;
        } else if still >= STUCK {
            return End::Stopped;
        }
        hint::spin_loop();
        let now = read();
        still = if now == last { still + 1 } else { 0 };
        elapsed += u64::from(now.wrapping_sub(last) & mask);
        last = now;
    }
}

/// The PM timer's count, or 0 before [`init`].
fn read() -> u32 {
    let port = PORT.load(Ordering::Relaxed);
    if port == 0 {
        return 0;
    }
    // SAFETY: reading the PM timer has no side effects.
    unsafe { x86::inl(port) & MASK.load(Ordering::Relaxed) }
}
