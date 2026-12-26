// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What each CPU has checked and found, the BSP's heartbeat, and the run's end.

use core::arch::asm;
use core::fmt;
use core::hint::spin_loop;
use core::sync::atomic::Ordering::{Acquire, Relaxed, Release, SeqCst};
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
    /// Its L2's VMMCALLs: each ends a round, or has L1 print a line.
    pub exits: AtomicU64,
    /// The words that its checks compared.
    pub words: AtomicU64,
    /// The words that read wrong and then right, and those that still differed.
    pub transient: AtomicU64,
    pub lasting: AtomicU64,
    /// The exceptions that it took, and its L2's other exits.
    pub exceptions: AtomicU64,
}

pub static STATS: [Stats; MAX_CPUS] = [const {
    Stats {
        passes: AtomicU64::new(0),
        exits: AtomicU64::new(0),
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
/// The CPU that ends the run, plus one, or 0 while the run goes on.
static ENDER: AtomicUsize = AtomicUsize::new(0);
/// The CPUs yet to stop, a bit each: all of them until the run's clock starts.
static RUNNING: AtomicUsize = AtomicUsize::new(usize::MAX);
/// Whether any CPU found a word that differed, or took an exception.
static FOUND: AtomicBool = AtomicBool::new(false);

/// Starts the run's clock, for a run of `seconds` on `cpus` CPUs. START comes last: once it's set, an
/// exception starts the CPU's checks again, which need the deadline to end.
pub fn start(seconds: u64, cpus: usize) {
    let now = time::rdtsc();
    CPUS.store(cpus, Relaxed);
    RUNNING.store((1 << cpus) - 1, SeqCst);
    DEADLINE.store(now + seconds * time::ms(1000), Relaxed);
    NEXT_BEAT.store(now + time::ms(BEAT_MS), Relaxed);
    START.store(now, Release);
}

/// Whether the run's clock has started, with its deadline set.
pub fn started() -> bool {
    START.load(Acquire) != 0
}

/// Fails the run: a CPU found a word that differs, or took an exception.
pub fn found() {
    FOUND.store(true, SeqCst);
}

/// Whether CPU `cpu` ends the run.
pub fn ends(cpu: usize) -> bool {
    ENDER.load(SeqCst) == cpu + 1
}

/// Whether CPU `cpu` has stopped, so that what it does now comes after the run.
pub fn stopped(cpu: usize) -> bool {
    RUNNING.load(SeqCst) & 1 << cpu == 0
}

/// Stops CPU `cpu` for good, as the run ends, or after an exception in its report. Its bit clears at
/// once, and only once, so an exception that a stopped CPU takes can't count it again. The CPU that
/// ends the run never stops, so if no CPU is left, none will end it, and the last one fails it here.
pub fn stop(cpu: usize) -> ! {
    let others = !(1 << cpu);
    if RUNNING.fetch_and(others, SeqCst) & others == 0 {
        serial::exit(false);
    }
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
        write!(f, " exits={} words={words}", sum(|s| &s.exits))?;
        write!(
            f,
            " transient={transient} lasting={lasting} exceptions={exceptions}"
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
            finish(cpu);
        }
        stop(cpu);
    }
}

/// Ends the run, on CPU `cpu`, once the other CPUs have stopped, each at its next tick, so all that
/// they found is in. QEMU exits with 33 if every CPU made a pass, each of which follows a round of its
/// L2 unless there's none, and no CPU found a word that differed or took an exception, else with 35.
/// CPUs that are yet to stop after STOP_MS, as a stuck one would be, fail the run too.
fn finish(cpu: usize) -> ! {
    let others = || RUNNING.load(SeqCst) & !(1 << cpu);
    let wait = time::rdtsc() + time::ms(STOP_MS);
    while others() != 0 && time::rdtsc() < wait {
        spin_loop();
    }
    let unstopped = others().count_ones();
    let mut cpus = STATS[..CPUS.load(Relaxed)].iter();
    let checked = cpus.all(|stats| stats.passes.load(Relaxed) != 0);
    let clean = unstopped == 0 && checked && !FOUND.load(SeqCst);
    serial::last(
        format_args!("wrr: done {Totals} unstopped={unstopped}"),
        clean,
    )
}
