// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What each CPU has done, the BSP's heartbeat, and the run's end.

use core::fmt;
use core::sync::atomic::Ordering::Relaxed;
use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize};

use crate::{MAX_CPUS, say, serial, time};

/// The heartbeat's period, in milliseconds.
const BEAT_MS: u64 = 10_000;

/// What a CPU has done, on a cache line of its own, which only that CPU writes.
#[repr(align(64))]
pub struct Stats {
    /// Rounds of its loop.
    pub passes: AtomicU64,
}

pub static STATS: [Stats; MAX_CPUS] = [const {
    Stats {
        passes: AtomicU64::new(0),
    }
}; MAX_CPUS];
static CPUS: AtomicUsize = AtomicUsize::new(1);
static START: AtomicU64 = AtomicU64::new(0);
static DEADLINE: AtomicU64 = AtomicU64::new(u64::MAX);
static NEXT_BEAT: AtomicU64 = AtomicU64::new(u64::MAX);
static DONE: AtomicBool = AtomicBool::new(false);

/// Starts the run's clock, for a run of `seconds` on `cpus` CPUs.
pub fn start(seconds: u64, cpus: usize) {
    let now = time::rdtsc();
    CPUS.store(cpus, Relaxed);
    START.store(now, Relaxed);
    DEADLINE.store(now + seconds * time::ms(1000), Relaxed);
    NEXT_BEAT.store(now + time::ms(BEAT_MS), Relaxed);
}

/// Counts a round of CPU `cpu`'s loop.
pub fn pass(cpu: usize) {
    STATS[cpu].passes.fetch_add(1, Relaxed);
}

/// The time since the run's start, and each CPU's passes.
struct Totals;

impl fmt::Display for Totals {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let elapsed = time::rdtsc() - START.load(Relaxed);
        write!(f, "t={} passes=", elapsed / time::ms(1000))?;
        for (cpu, stats) in STATS[..CPUS.load(Relaxed)].iter().enumerate() {
            let separator = if cpu == 0 { "" } else { "/" };
            write!(f, "{separator}{}", stats.passes.load(Relaxed))?;
        }
        Ok(())
    }
}

/// The BSP's heartbeat, and the run's end, on whichever CPU sees it first.
pub fn tick(cpu: usize) {
    let now = time::rdtsc();
    if cpu == 0 && now >= NEXT_BEAT.load(Relaxed) {
        NEXT_BEAT.store(now + time::ms(BEAT_MS), Relaxed);
        say!("wrr: beat {Totals}");
    }
    if now >= DEADLINE.load(Relaxed) && !DONE.swap(true, Relaxed) {
        say!("wrr: done {Totals}");
        serial::exit(true);
    }
}
