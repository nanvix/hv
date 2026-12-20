// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What each CPU has checked and found, the BSP's heartbeat, and the run's end.

use core::arch::asm;
use core::fmt;
use core::hint::spin_loop;
use core::sync::atomic::Ordering::{Relaxed, SeqCst};
use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize};

use crate::{MAX_CPUS, say, serial, time};

/// The heartbeat's period, in milliseconds.
const BEAT_MS: u64 = 10_000;
/// How long the run's end waits for the other CPUs to stop, in milliseconds: long enough for a vCPU
/// that a loaded host deschedules to finish its round.
const STOP_MS: u64 = 30_000;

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
/// The CPU that ends the run, plus one, or 0 while the run goes on; and the CPUs yet to stop.
static ENDER: AtomicUsize = AtomicUsize::new(0);
static RUNNING: AtomicUsize = AtomicUsize::new(0);
/// Whether any CPU found a word that differed, or took an exception.
static FOUND: AtomicBool = AtomicBool::new(false);

/// Starts the run's clock, for a run of `seconds` on `cpus` CPUs.
pub fn start(seconds: u64, cpus: usize) {
    let now = time::rdtsc();
    CPUS.store(cpus, Relaxed);
    RUNNING.store(cpus, SeqCst);
    START.store(now, Relaxed);
    DEADLINE.store(now + seconds * time::ms(1000), Relaxed);
    NEXT_BEAT.store(now + time::ms(BEAT_MS), Relaxed);
}

/// Whether the run's clock has started.
pub fn started() -> bool {
    START.load(Relaxed) != 0
}

/// Fails the run: a CPU found a word that differs, or took an exception.
pub fn found() {
    FOUND.store(true, SeqCst);
}

/// Whether CPU `cpu` ends the run.
pub fn ends(cpu: usize) -> bool {
    ENDER.load(SeqCst) == cpu + 1
}

/// Stops this CPU for good, as the run ends.
pub fn stop() -> ! {
    RUNNING.fetch_sub(1, SeqCst);
    loop {
        // SAFETY: HLT with interrupts masked parks the CPU for good.
        unsafe { asm!("cli", "hlt", options(nomem, nostack)) };
    }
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

/// The BSP's heartbeat, and the run's end. The first CPU to see the deadline ends the run, and so
/// does that CPU again if an exception cut its end short; the others stop there.
pub fn tick(cpu: usize) {
    let now = time::rdtsc();
    if cpu == 0 && now >= NEXT_BEAT.load(Relaxed) {
        NEXT_BEAT.store(now + time::ms(BEAT_MS), Relaxed);
        say!("wrr: beat {Totals}");
    }
    if now >= DEADLINE.load(Relaxed) {
        let ender = ENDER.compare_exchange(0, cpu + 1, SeqCst, SeqCst);
        if ender.is_ok() || ends(cpu) {
            finish();
        }
        stop();
    }
}

/// Ends the run once the other CPUs have stopped, each at its next tick, so all that they found is
/// in. QEMU exits with 33 if no CPU found a word that differed or took an exception, else with 35.
/// CPUs that are yet to stop after STOP_MS, as a stuck one would be, fail the run too.
fn finish() -> ! {
    let wait = time::rdtsc() + time::ms(STOP_MS);
    while RUNNING.load(SeqCst) > 1 && time::rdtsc() < wait {
        spin_loop();
    }
    let unstopped = RUNNING.load(SeqCst) - 1;
    let clean = unstopped == 0 && !FOUND.load(SeqCst);
    serial::last(
        format_args!("wrr: done {Totals} unstopped={unstopped}"),
        clean,
    )
}
