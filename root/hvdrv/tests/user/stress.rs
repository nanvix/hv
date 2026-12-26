// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The run-loop stress test (docs/hvdrv.md, "Testing"; PLAN §9.4): a VP per CPU that the test may
//! run on spins, each run by its own thread, while signals, migrations, timer interrupts, and CPU
//! hotplug hit the threads and their CPUs. Every run must end only for a signal or
//! `immediate_exit`, signals must stop every VP's runs, every VP must keep dispatching, and the
//! partition must tear down whole.
//!
//! With `--fake`, it runs against the fake hv, whose VPs spin while their RAX is `SPIN`. Without
//! it, it runs against hv, whose VPs spin on a `jmp $` at the reset vector: interrupts and hv's
//! own bounds end their dispatches. `--no-hotplug` leaves CPU hotplug out, and `--pin` keeps VP
//! `i`'s thread on the test's `i`th CPU, or brings it back there after hotplug, instead of
//! migrating the threads; with both, no VP changes CPUs.

use std::{
    ffi::c_int,
    fs::{self, File},
    io,
    mem::offset_of,
    process,
    sync::{
        Barrier,
        atomic::{AtomicBool, AtomicI32, AtomicU64, Ordering},
    },
    thread,
    time::{Duration, Instant},
};

use crate::{
    EINTR, Outcome, call,
    hv_abi::{
        memory::Access,
        run_page::{ControlPage, RegisterPage},
    },
    hvcall::{stats, vp_stats},
    memory::Memory,
    open,
    partitions::{create, delete, finalize},
    run::wait,
    uapi,
    vps::{RunPage, create_vp, run_page},
};

unsafe extern "C" {
    fn signal(signum: c_int, handler: extern "C" fn(c_int)) -> usize;
    fn pthread_self() -> u64;
    fn pthread_kill(thread: u64, signal: c_int) -> c_int;
    fn gettid() -> c_int;
    fn sched_getcpu() -> c_int;
    fn sched_getaffinity(pid: c_int, size: usize, mask: *mut u64) -> c_int;
    fn sched_setaffinity(pid: c_int, size: usize, mask: *const u64) -> c_int;
}

const SIGUSR1: c_int = 10;
/// The CPUs that an affinity mask holds.
const MASK_CPUS: usize = 1024;
/// The fake hv's RAX for a VP that spins.
const SPIN: u64 = 0x5350_494e;
const IMMEDIATE_EXIT: usize = offset_of!(ControlPage, immediate_exit);
const RAX: usize = uapi::PAGE_SIZE + offset_of!(RegisterPage, gp);
/// The guest page of the reset vector, at 4 GiB - 16 in real mode, and the `jmp $` there.
const RESET_PAGE: u64 = 0xffff_f000;
const JMP_SELF: [u8; 2] = [0xeb, 0xfe];

extern "C" fn on_signal(_: c_int) {}

/// What a VP's thread saw.
#[derive(Default)]
struct Runs {
    /// The thread's ID and pthread, for migrations and signals.
    tid: AtomicI32,
    pthread: AtomicU64,
    exits: AtomicU64,
    interrupted: AtomicU64,
    failures: AtomicU64,
}

/// How the stress test runs.
pub(crate) struct Options {
    /// Against the fake hv, not hv.
    pub(crate) fake: bool,
    /// With CPU hotplug.
    pub(crate) hotplug: bool,
    /// With VP `i`'s thread on the test's `i`th CPU, and no migrations.
    pub(crate) pin: bool,
    pub(crate) seconds: u64,
}

/// Runs the stress test as `options` say.
pub(crate) fn stress(options: &Options) -> Outcome {
    let file = open().map_err(|e| format!("open: {e}"))?;
    let mut info = uapi::Info::default();
    call(&file, uapi::GET_INFO, &mut info).map_err(|e| format!("GET_INFO: {e}"))?;
    let cpus = affinity().map_err(|e| format!("sched_getaffinity: {e}"))?;
    let vps = cpus.len().min(info.max_vps as usize) as u32;
    let before = stats(&file)?;
    let id = create(&file)?;
    let mut pages = Vec::new();
    for vp in 0..vps {
        let (result, offset, _) = create_vp(&file, id, vp);
        result.map_err(|e| format!("CREATE_VP {vp}: {e}"))?;
        pages.push(run_page(&file, offset)?);
    }
    let _guest = guest(&file, id, &pages, options.fake)?;
    finalize(&file, id)
        .0
        .map_err(|e| format!("FINALIZE_PARTITION: {e}"))?;
    // SAFETY: The handler does nothing.
    unsafe { signal(SIGUSR1, on_signal) };
    let runs: Vec<Runs> = (0..vps).map(|_| Runs::default()).collect();
    let stop = AtomicBool::new(false);
    // The threads that pin themselves do so before CPU hotplug starts, which could refuse them.
    let pinning = cpus.len() + if options.pin { vps as usize } else { 0 };
    let pinned = Barrier::new(pinning + 1);
    // Each thread returns how many of its operations failed, but a VP's thread counts them in its
    // `Runs`. Until `stop`, only signals stop runs, so the scope also returns how many each VP's
    // signals stopped.
    let (failed, signalled): (u64, Vec<u64>) = thread::scope(|scope| {
        let (file, runs, cpus, stop, pinned) = (&file, &runs, &cpus, &stop, &pinned);
        let runners: Vec<_> = (0..vps)
            .zip(runs)
            .map(|(vp, runs)| {
                // There are no more VPs than CPUs.
                let cpu = options.pin.then(|| cpus[vp as usize]);
                scope.spawn(move || {
                    run(file, id, vp, cpu, runs, stop, pinned);
                    0
                })
            })
            .collect();
        let mut workers: Vec<_> = cpus
            .iter()
            .map(|&cpu| scope.spawn(move || timers(cpu, stop, pinned)))
            .collect();
        pinned.wait();
        workers.push(scope.spawn(move || {
            signals(runs, stop);
            0
        }));
        if !options.pin {
            workers.push(scope.spawn(move || {
                migrations(runs, stop, cpus);
                0
            }));
        }
        if options.hotplug {
            workers.push(scope.spawn(move || hotplug(stop, cpus)));
        }
        thread::sleep(Duration::from_secs(options.seconds));
        let signalled = runs
            .iter()
            .map(|runs| runs.interrupted.load(Ordering::Relaxed))
            .collect();
        stop.store(true, Ordering::Release);
        for page in &pages {
            page.write(IMMEDIATE_EXIT, 1u8);
        }
        // Until the joins below, after every thread is done, the runners' handles keep the thread
        // IDs that signals use valid. A run that doesn't stop would hang the joins, and the
        // scope's, so the test ends instead.
        let stopped = wait("stopping", || {
            for (runner, runs) in runners.iter().zip(runs) {
                let pthread = runs.pthread.load(Ordering::Acquire);
                if !runner.is_finished() && pthread != 0 {
                    // SAFETY: The thread's handle keeps its ID valid.
                    unsafe { pthread_kill(pthread, SIGUSR1) };
                }
            }
            Ok(runners
                .iter()
                .chain(&workers)
                .all(|thread| thread.is_finished()))
        });
        if stopped.is_err() {
            let running: Vec<u32> = (0..vps)
                .zip(&runners)
                .filter_map(|(vp, runner)| (!runner.is_finished()).then_some(vp))
                .collect();
            println!("stress: FAIL: the threads don't stop; VPs still running: {running:?}");
            process::exit(1);
        }
        let threads = runners.into_iter().chain(workers);
        let failed = threads.map(|thread| thread.join().unwrap_or(1)).sum();
        (failed, signalled)
    });
    let mut failures = Vec::new();
    for ((vp, runs), signalled) in (0..vps).zip(&runs).zip(signalled) {
        let stats = vp_stats(&file, id, vp)?;
        let exits = runs.exits.load(Ordering::Relaxed);
        println!(
            "stress: VP {vp}: {} dispatches, {} interrupted, {exits} exits, {signalled} runs stopped by signals",
            stats.dispatches, stats.interrupted
        );
        if runs.failures.load(Ordering::Relaxed) > 0 || stats.dispatches == 0 {
            failures.push(format!("VP {vp} failed or didn't dispatch"));
        }
        if signalled == 0 {
            failures.push(format!("no signal stopped a run of VP {vp}"));
        }
    }
    if failed > 0 {
        failures.push(format!(
            "{failed} timer pins, CPU hotplug operations, or threads failed"
        ));
    }
    drop(pages);
    delete(&file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))?;
    // The teardown withdraws what was deposited for the partition, and may withdraw frames that
    // earlier teardowns left too, but never leaves more.
    let after = stats(&file)?;
    if after.partitions != before.partitions || after.pool_frames > before.pool_frames {
        failures.push(format!(
            "the partition didn't go whole: {before:?} before, {after:?} after"
        ));
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(failures.join("; "))
    }
}

/// Makes the VPs spin: with the fake hv, through their RAX; with hv, on a `jmp $` at the reset
/// vector, in a page that the returned memory backs.
pub(crate) fn guest(
    file: &File,
    partition: u64,
    pages: &[RunPage],
    fake: bool,
) -> Result<Option<Memory>, String> {
    if fake {
        for page in pages {
            page.write(RAX, SPIN);
        }
        return Ok(None);
    }
    let memory = Memory::small(uapi::PAGE_SIZE as u64)?;
    memory.write(0xff0, &JMP_SELF);
    let mut arg = uapi::MapGpa {
        partition,
        guest_address: RESET_PAGE,
        user_address: memory.address(),
        size: uapi::PAGE_SIZE as u64,
        access: (Access::READ.0 | Access::WRITE.0 | Access::EXECUTE.0) as u32,
        ..Default::default()
    };
    call(file, uapi::MAP_GPA, &mut arg).map_err(|e| format!("MAP_GPA of the reset vector: {e}"))?;
    Ok(Some(memory))
}

/// Runs VP `vp` until `stop`, on `cpu` if there's one, which it pins itself to before `pinned`:
/// every run must end for a signal or `immediate_exit`, or exit to the VMM, which a spinning VP
/// doesn't.
fn run(
    file: &File,
    partition: u64,
    vp: u32,
    cpu: Option<usize>,
    runs: &Runs,
    stop: &AtomicBool,
    pinned: &Barrier,
) {
    // SAFETY: Neither call has preconditions.
    unsafe {
        runs.tid.store(gettid(), Ordering::Release);
        runs.pthread.store(pthread_self(), Ordering::Release);
    }
    if let Some(cpu) = cpu {
        let result = pin(0, cpu);
        pinned.wait();
        if let Err(error) = result {
            println!("stress: VP {vp}: can't pin its thread to CPU {cpu}: {error}");
            runs.failures.fetch_add(1, Ordering::Relaxed);
            return;
        }
    }
    while !stop.load(Ordering::Acquire) {
        if let Some(cpu) = cpu {
            stay(cpu);
        }
        let mut arg = uapi::Vp {
            partition,
            vp,
            ..Default::default()
        };
        let counter = match call(file, uapi::RUN_VP, &mut arg) {
            Ok(()) => &runs.exits,
            Err(error) if error.raw_os_error() == Some(EINTR) => &runs.interrupted,
            Err(error) => {
                println!("stress: VP {vp}: RUN_VP: {error}, status {:#x}", arg.status);
                runs.failures.fetch_add(1, Ordering::Relaxed);
                return;
            }
        };
        counter.fetch_add(1, Ordering::Relaxed);
    }
}

/// Signals every VP's thread each millisecond.
fn signals(runs: &[Runs], stop: &AtomicBool) {
    while !stop.load(Ordering::Acquire) {
        for runs in runs {
            let pthread = runs.pthread.load(Ordering::Acquire);
            if pthread != 0 {
                // SAFETY: The thread's handle keeps its ID valid until this is done, even if the
                // thread ended.
                unsafe { pthread_kill(pthread, SIGUSR1) };
            }
        }
        thread::sleep(Duration::from_millis(1));
    }
}

/// Moves a VP's thread to another of `cpus` every 2 ms, which takes an IPI, or the stopper thread.
/// Each round of the VPs moves every thread one CPU further than the round before.
fn migrations(runs: &[Runs], stop: &AtomicBool, cpus: &[usize]) {
    let mut turn = 0;
    while !stop.load(Ordering::Acquire) {
        let (vp, round) = (turn % runs.len(), turn / runs.len());
        let tid = runs[vp].tid.load(Ordering::Acquire);
        // A CPU that hotplug took offline refuses the thread, which stays where it is.
        if tid != 0 {
            let _ = pin(tid, cpus[(vp + round) % cpus.len()]);
        }
        turn += 1;
        thread::sleep(Duration::from_millis(2));
    }
}

/// The CPUs that the test may run on, in order: those of its affinity mask, which only holds
/// online CPUs.
pub(crate) fn affinity() -> io::Result<Vec<usize>> {
    let mut mask = [0u64; MASK_CPUS / 64];
    // SAFETY: The mask is as large as the size says.
    if unsafe { sched_getaffinity(0, size_of_val(&mask), mask.as_mut_ptr()) } != 0 {
        return Err(io::Error::last_os_error());
    }
    let set = |cpu: usize| mask[cpu / 64] & (1 << (cpu % 64)) != 0;
    Ok((0..MASK_CPUS).filter(|&cpu| set(cpu)).collect())
}

/// Moves thread `tid` (the calling thread for 0) to `cpu`, and keeps it there.
fn pin(tid: c_int, cpu: usize) -> io::Result<()> {
    let mut mask = [0u64; MASK_CPUS / 64];
    mask[cpu / 64] |= 1 << (cpu % 64);
    // SAFETY: The mask is as large as the size says.
    if unsafe { sched_setaffinity(tid, size_of_val(&mask), mask.as_ptr()) } != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

/// Moves the calling thread, which `pin` kept on `cpu`, back there if CPU hotplug moved it: once
/// its only CPU goes offline, a thread may run on any CPU, even after that one is back. An offline
/// CPU refuses the thread, which tries again on its next call.
fn stay(cpu: usize) {
    // SAFETY: `sched_getcpu` has no preconditions.
    if unsafe { sched_getcpu() } != cpu as c_int {
        let _ = pin(0, cpu);
    }
}

/// Sleeps on `cpu`, which it pins itself to before `pinned`, for 50 µs at a time: each wakeup is a
/// timer interrupt there. Returns 1 if it can't pin itself, and 0 otherwise.
fn timers(cpu: usize, stop: &AtomicBool, pinned: &Barrier) -> u64 {
    let result = pin(0, cpu);
    pinned.wait();
    if let Err(error) = result {
        println!("stress: can't pin a timer thread to CPU {cpu}: {error}");
        return 1;
    }
    while !stop.load(Ordering::Acquire) {
        stay(cpu);
        thread::sleep(Duration::from_micros(50));
    }
    0
}

/// Takes each of `cpus` but the first offline and back, in turn, every 100 ms; returns how many of
/// the operations failed.
fn hotplug(stop: &AtomicBool, cpus: &[usize]) -> u64 {
    let online = |cpu: usize, value: &str| -> io::Result<()> {
        fs::write(format!("/sys/devices/system/cpu/cpu{cpu}/online"), value)
    };
    let (mut failures, start) = (0, Instant::now());
    let others = cpus.get(1..).unwrap_or_default();
    let mut turn = 0;
    while !others.is_empty() && !stop.load(Ordering::Acquire) {
        let cpu = others[turn % others.len()];
        turn += 1;
        for value in ["0", "1"] {
            if let Err(error) = online(cpu, value) {
                println!(
                    "stress: CPU {cpu} online={value}: {error}, at {:?}",
                    start.elapsed()
                );
                failures += 1;
            }
            thread::sleep(Duration::from_millis(50));
        }
    }
    failures
}
