// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What each CPU has checked and found, the BSP's heartbeat, and the run's end.

use core::fmt;
use core::sync::atomic::Ordering::Relaxed;
use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize};

use crate::{MAX_CPUS, say, serial, time};

/// The heartbeat's period, in milliseconds.
const BEAT_MS: u64 = 10_000;

/// What a CPU has checked and found, on a cache line of its own, which only that CPU writes.
#[repr(align(64))]
pub struct Stats {
    /// Rounds of its checks.
    pub passes: AtomicU64,
    /// The words that its checks compared.
    pub words: AtomicU64,
    /// The words that read wrong and then right, and those that still differed.
    pub transient: AtomicU64,
    pub lasting: AtomicU64,
    /// The exceptions that it took.
    pub exceptions: AtomicU64,
}

pub static STATS: [Stats; MAX_CPUS] = [const {
    Stats {
        passes: AtomicU64::new(0),
        words: AtomicU64::new(0),
        transient: AtomicU64::new(0),
        lasting: AtomicU64::new(0),
        exceptions: AtomicU64::new(0),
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

/// The time since the run's start, each CPU's passes, and the CPUs' other counts.
struct Totals;

impl fmt::Display for Totals {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let cpus = &STATS[..CPUS.load(Relaxed)];
        let elapsed = time::rdtsc() - START.load(Relaxed);
        write!(f, "t={} passes=", elapsed / time::ms(1000))?;
        for (cpu, stats) in cpus.iter().enumerate() {
            let separator = if cpu == 0 { "" } else { "/" };
            write!(f, "{separator}{}", stats.passes.load(Relaxed))?;
        }
        let sum = |count: fn(&Stats) -> &AtomicU64| -> u64 {
            cpus.iter().map(|stats| count(stats).load(Relaxed)).sum()
        };
        let (words, transient) = (sum(|s| &s.words), sum(|s| &s.transient));
        let (lasting, exceptions) = (sum(|s| &s.lasting), sum(|s| &s.exceptions));
        write!(
            f,
            " words={words} transient={transient} lasting={lasting} exceptions={exceptions}"
        )
    }
}

/// Whether no CPU found a word that differed, or took an exception.
fn clean() -> bool {
    STATS[..CPUS.load(Relaxed)].iter().all(|stats| {
        let counts = [&stats.transient, &stats.lasting, &stats.exceptions];
        counts.iter().all(|count| count.load(Relaxed) == 0)
    })
}

/// The BSP's heartbeat, and the run's end, on whichever CPU sees it first: QEMU exits with 33 if
/// the run was clean, else with 35.
pub fn tick(cpu: usize) {
    let now = time::rdtsc();
    if cpu == 0 && now >= NEXT_BEAT.load(Relaxed) {
        NEXT_BEAT.store(now + time::ms(BEAT_MS), Relaxed);
        say!("wrr: beat {Totals}");
    }
    if now >= DEADLINE.load(Relaxed) && !DONE.swap(true, Relaxed) {
        say!("wrr: done {Totals}");
        serial::exit(clean());
    }
}
