// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The time-stamp counter, which the BSP calibrates against the PIT at boot.

use core::arch::asm;
use core::fmt;
use core::hint::spin_loop;
use core::sync::atomic::{AtomicU64, Ordering};

use crate::serial::{inb, outb};

/// TSC ticks per millisecond: a guess, for a report during the boot, until `calibrate` counts them.
static KHZ: AtomicU64 = AtomicU64::new(1_000_000);

pub fn rdtsc() -> u64 {
    let (low, high): (u32, u32);
    // SAFETY: RDTSC only reads the time-stamp counter.
    unsafe { asm!("rdtsc", out("eax") low, out("edx") high, options(nomem, nostack)) };
    u64::from(high) << 32 | u64::from(low)
}

/// Counts the TSC's ticks over 50 ms of the PIT's channel 2, which counts at 1.193182 MHz, 5 times,
/// and keeps the median: a vCPU that the host deschedules past either end of a try miscounts it.
pub fn calibrate() {
    let mut tries: [u64; 5] = core::array::from_fn(|_| pit_ticks());
    tries.sort_unstable();
    KHZ.store((tries[2] / 50).max(1), Ordering::Relaxed);
}

/// The TSC's ticks over the PIT channel 2's count of 50 ms.
fn pit_ticks() -> u64 {
    const COUNT: u16 = 59_659;
    outb(0x61, (inb(0x61) & !0x02) | 0x01); // channel 2's gate on, the speaker off
    outb(0x43, 0xb0); // channel 2: mode 0, the count's low byte, then its high byte
    outb(0x42, COUNT as u8);
    outb(0x42, (COUNT >> 8) as u8);
    let start = rdtsc();
    while inb(0x61) & 0x20 == 0 {
        spin_loop(); // until the channel's output rises, at the count's end
    }
    rdtsc() - start
}

/// `ms` milliseconds, in TSC ticks.
pub fn ms(ms: u64) -> u64 {
    ms * KHZ.load(Ordering::Relaxed)
}

/// Spins for `ticks` TSC ticks. It's inlined, as the re-reads of a wrong word wait with it, and its
/// own page may be the one that reads wrong.
#[inline(always)]
pub fn wait(ticks: u64) {
    let end = rdtsc() + ticks;
    while rdtsc() < end {
        spin_loop();
    }
}

/// A number of TSC ticks, shown in microseconds to a tenth.
pub struct Us(pub u64);

impl fmt::Display for Us {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let tenths = self.0 * 10_000 / KHZ.load(Ordering::Relaxed);
        write!(f, "{}.{}", tenths / 10, tenths % 10)
    }
}
