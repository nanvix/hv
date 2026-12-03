// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The run-loop stress test (docs/hvdrv.md, "Testing"; PLAN §9.4): a VP per CPU spins, each run by
//! its own thread, while signals, migrations, timer interrupts, and CPU hotplug hit the threads
//! and their CPUs. Every run must end only for a signal or `immediate_exit`, every VP must keep
//! dispatching, and the partition must tear down whole.
//!
//! With `--fake`, it runs against the fake hv, whose VPs spin while their RAX is `SPIN`. Without
//! it, it runs against hv, whose VPs spin on a `jmp $` at the reset vector: interrupts and hv's
//! own bounds end their dispatches. `--no-hotplug` leaves CPU hotplug out, and `--pin` keeps VP
//! `i`'s thread on CPU `i` instead of migrating the threads; with both, no VP changes CPUs.

use std::{
    ffi::c_int,
    fs::{self, File},
    io,
    mem::offset_of,
    sync::atomic::{AtomicBool, AtomicI32, AtomicU64, Ordering},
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
    uapi,
    vps::{RunPage, create_vp, run_page},
};

unsafe extern "C" {
    fn signal(signum: c_int, handler: extern "C" fn(c_int)) -> usize;
    fn pthread_self() -> u64;
    fn pthread_kill(thread: u64, signal: c_int) -> c_int;
    fn gettid() -> c_int;
    fn sched_setaffinity(pid: c_int, size: usize, mask: *const u64) -> c_int;
}

const SIGUSR1: c_int = 10;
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
    /// With VP `i`'s thread on CPU `i`, and no migrations.
    pub(crate) pin: bool,
    pub(crate) seconds: u64,
}

/// Runs the stress test as `options` say.
pub(crate) fn stress(options: &Options) -> Outcome {
    let file = open().map_err(|e| format!("open: {e}"))?;
    let mut info = uapi::Info::default();
    call(&file, uapi::GET_INFO, &mut info).map_err(|e| format!("GET_INFO: {e}"))?;
    let cpus = thread::available_parallelism().map_or(1, |cpus| cpus.get());
    let vps = cpus.min(info.max_vps as usize) as u32;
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
    let hotplug_failures = thread::scope(|scope| {
        for (vp, runs) in (0..vps).zip(&runs) {
            let (file, stop) = (&file, &stop);
            // There are no more VPs than CPUs.
            let cpu = options.pin.then_some(vp as usize);
            scope.spawn(move || run(file, id, vp, cpu, runs, stop));
        }
        scope.spawn(|| signals(&runs, &stop));
        if !options.pin {
            scope.spawn(|| migrations(&runs, &stop, cpus));
        }
        for _ in 0..cpus {
            scope.spawn(|| timers(&stop));
        }
        let hotplug = options
            .hotplug
            .then(|| scope.spawn(|| hotplug(&stop, cpus)));
        thread::sleep(Duration::from_secs(options.seconds));
        stop.store(true, Ordering::Release);
        for page in &pages {
            page.write(IMMEDIATE_EXIT, 1u8);
        }
        hotplug.map_or(0, |hotplug| hotplug.join().unwrap_or(1))
    });
    let mut failures = Vec::new();
    for (vp, runs) in (0..vps).zip(&runs) {
        let stats = vp_stats(&file, id, vp)?;
        let (exits, interrupted) = (
            runs.exits.load(Ordering::Relaxed),
            runs.interrupted.load(Ordering::Relaxed),
        );
        println!(
            "stress: VP {vp}: {} dispatches, {} interrupted, {exits} exits, {interrupted} runs stopped",
            stats.dispatches, stats.interrupted
        );
        if runs.failures.load(Ordering::Relaxed) > 0 || stats.dispatches == 0 {
            failures.push(format!("VP {vp} failed or didn't dispatch"));
        }
    }
    if hotplug_failures > 0 {
        failures.push(format!("{hotplug_failures} CPU hotplug operations failed"));
    }
    drop(pages);
    let before = stats(&file)?.partitions;
    delete(&file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))?;
    if stats(&file)?.partitions + 1 != before {
        failures.push("the partition didn't go".into());
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(failures.join("; "))
    }
}

/// Makes the VPs spin: with the fake hv, through their RAX; with hv, on a `jmp $` at the reset
/// vector, in a page that the returned memory backs.
fn guest(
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

/// Runs VP `vp` until `stop`, on `cpu` if there's one: every run must end for a signal or
/// `immediate_exit`, or exit to the VMM, which a spinning VP doesn't.
fn run(file: &File, partition: u64, vp: u32, cpu: Option<usize>, runs: &Runs, stop: &AtomicBool) {
    // SAFETY: Neither call has preconditions.
    unsafe {
        runs.tid.store(gettid(), Ordering::Release);
        runs.pthread.store(pthread_self(), Ordering::Release);
    }
    if let Some(cpu) = cpu {
        if let Err(error) = pin(0, cpu) {
            println!("stress: VP {vp}: can't pin its thread to CPU {cpu}: {error}");
            runs.failures.fetch_add(1, Ordering::Relaxed);
            return;
        }
    }
    while !stop.load(Ordering::Acquire) {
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
                // SAFETY: The thread runs until `stop`, after which this stops too.
                unsafe { pthread_kill(pthread, SIGUSR1) };
            }
        }
        thread::sleep(Duration::from_millis(1));
    }
}

/// Moves a VP's thread to another CPU every 2 ms, which takes an IPI, or the stopper thread.
fn migrations(runs: &[Runs], stop: &AtomicBool, cpus: usize) {
    let mut turn = 0;
    while !stop.load(Ordering::Acquire) {
        let tid = runs[turn % runs.len()].tid.load(Ordering::Acquire);
        // A CPU that hotplug took offline refuses the thread, which stays where it is.
        let _ = pin(tid, turn % cpus);
        turn += 1;
        thread::sleep(Duration::from_millis(2));
    }
}

/// Moves thread `tid` (the calling thread for 0) to `cpu`, and keeps it there.
fn pin(tid: c_int, cpu: usize) -> io::Result<()> {
    let mut mask = [0u64; 16];
    mask[cpu / 64] |= 1 << (cpu % 64);
    // SAFETY: The mask is as large as the size says.
    if unsafe { sched_setaffinity(tid, size_of_val(&mask), mask.as_ptr()) } != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

/// Sleeps for 50 µs at a time: each wakeup is a timer interrupt on the thread's CPU.
fn timers(stop: &AtomicBool) {
    while !stop.load(Ordering::Acquire) {
        thread::sleep(Duration::from_micros(50));
    }
}

/// Takes each CPU but the first offline and back, in turn, every 100 ms; returns how many of the
/// operations failed.
fn hotplug(stop: &AtomicBool, cpus: usize) -> u64 {
    let online = |cpu: usize, value: &str| -> io::Result<()> {
        fs::write(format!("/sys/devices/system/cpu/cpu{cpu}/online"), value)
    };
    let (mut failures, start) = (0, Instant::now());
    let mut cpu = 0;
    while cpus > 1 && !stop.load(Ordering::Acquire) {
        cpu = cpu % (cpus - 1) + 1;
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
