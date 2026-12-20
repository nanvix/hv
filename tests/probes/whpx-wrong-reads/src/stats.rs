// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What each CPU has checked and found, the BSP's heartbeat, and the run's end.

use core::fmt;
use core::hint::spin_loop;
use core::sync::atomic::Ordering::{Relaxed, SeqCst};
use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize};

use crate::{MAX_CPUS, say, serial, time};

/// The heartbeat's period, in milliseconds.
const BEAT_MS: u64 = 10_000;
/// How long the run's end waits for the reports under way, in milliseconds: longer than a word's
/// re-reads take.
const REPORTS_MS: u64 = 1_000;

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
/// Whether any CPU found a word that differed, or took an exception, and how many reports of them
/// are under way.
static FOUND: AtomicBool = AtomicBool::new(false);
static REPORTING: AtomicUsize = AtomicUsize::new(0);

/// Starts the run's clock, for a run of `seconds` on `cpus` CPUs.
pub fn start(seconds: u64, cpus: usize) {
    let now = time::rdtsc();
    CPUS.store(cpus, Relaxed);
    START.store(now, Relaxed);
    DEADLINE.store(now + seconds * time::ms(1000), Relaxed);
    NEXT_BEAT.store(now + time::ms(BEAT_MS), Relaxed);
}

/// Whether the run's clock has started.
pub fn started() -> bool {
    START.load(Relaxed) != 0
}

/// Fails the run as soon as a CPU finds a word that differs or takes an exception, and starts its
/// report, which the run's end waits for.
pub fn found() {
    FOUND.store(true, SeqCst);
    REPORTING.fetch_add(1, SeqCst);
}

/// Ends a report that `found` started.
pub fn reported() {
    REPORTING.fetch_sub(1, SeqCst);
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

/// The BSP's heartbeat, and the run's end, on whichever CPU sees it first.
pub fn tick(cpu: usize) {
    let now = time::rdtsc();
    if cpu == 0 && now >= NEXT_BEAT.load(Relaxed) {
        NEXT_BEAT.store(now + time::ms(BEAT_MS), Relaxed);
        say!("wrr: beat {Totals}");
    }
    if now >= DEADLINE.load(Relaxed) && !DONE.swap(true, SeqCst) {
        finish();
    }
}

/// Whether the run's time is up, and a CPU has begun to end it.
pub fn done() -> bool {
    DONE.load(SeqCst)
}

/// Ends the run once the reports under way end, or REPORTS_MS passes: QEMU exits with 33 if no CPU
/// found a word that differed or took an exception, else with 35.
pub fn finish() -> ! {
    let wait = time::rdtsc() + time::ms(REPORTS_MS);
    while REPORTING.load(SeqCst) != 0 && time::rdtsc() < wait {
        spin_loop();
    }
    let clean = !FOUND.load(SeqCst);
    serial::last(format_args!("wrr: done {Totals}"), clean)
}
