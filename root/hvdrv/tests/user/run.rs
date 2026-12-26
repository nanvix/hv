// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! `RUN_VP` and its run loop (PLAN §4.4), against the fake hv's VPs: each exits to the VMM with a
//! halt at every third dispatch, and the dispatches before it are interrupted; one whose RAX is
//! `SPIN` is interrupted until a signal or `immediate_exit` stops its run.

use std::{
    ffi::c_int,
    fs::File,
    io,
    mem::offset_of,
    process,
    sync::atomic::{AtomicU64, Ordering},
    thread,
    time::{Duration, Instant},
};

use crate::{
    EBUSY, EINTR, ENOENT, INVALID_PARTITION_STATE, Outcome, call, fails,
    hv_abi::{
        diag::VpStats,
        message::{MessageHeader, MessageType},
        run_page::{ControlPage, RegisterPage},
    },
    hvcall::{get_rip, vp_stats},
    memory::STALE,
    open,
    partitions::{create, delete, finalize},
    state::{XSAVE, state},
    uapi,
    vps::{RunPage, create_vp, delete_vp, run_page},
};

unsafe extern "C" {
    pub(crate) fn signal(signum: c_int, handler: extern "C" fn(c_int)) -> usize;
    pub(crate) fn pthread_self() -> u64;
    pub(crate) fn pthread_kill(thread: u64, signal: c_int) -> c_int;
}

pub(crate) const SIGUSR1: c_int = 10;
/// The fake hv's RAX for a VP that spins.
const SPIN: u64 = 0x5350_494e;
pub(crate) const IMMEDIATE_EXIT: usize = offset_of!(ControlPage, immediate_exit);
pub(crate) const RAX: usize = uapi::PAGE_SIZE + offset_of!(RegisterPage, gp);
/// How long a run may take to stop.
const DEADLINE: Duration = Duration::from_secs(10);

pub(crate) extern "C" fn on_signal(_: c_int) {}

/// Runs VP `vp`; returns the result and the status that hvdrv left, which starts `STALE`.
pub(crate) fn run_vp(file: &File, partition: u64, vp: u32) -> (io::Result<()>, u16) {
    let mut arg = uapi::Vp {
        partition,
        vp,
        status: STALE,
        ..Default::default()
    };
    (call(file, uapi::RUN_VP, &mut arg), arg.status)
}

/// A finalized partition with VP 0, and its mapped run page.
fn running(file: &File) -> Result<(u64, RunPage), String> {
    let id = create(file)?;
    let (result, offset, _) = create_vp(file, id, 0);
    result.map_err(|e| format!("CREATE_VP: {e}"))?;
    let page = run_page(file, offset)?;
    finalize(file, id)
        .0
        .map_err(|e| format!("FINALIZE_PARTITION: {e}"))?;
    Ok((id, page))
}

fn counts(stats: VpStats) -> (u64, u64, u64) {
    (stats.dispatches, stats.interrupted, stats.vmm_exits)
}

/// A run loops over interrupted dispatches until an exit needs the VMM, whose message is in the
/// run page.
pub(crate) fn lifecycle(file: &File) -> Outcome {
    let id = create(file)?;
    let (result, offset, _) = create_vp(file, id, 0);
    result.map_err(|e| format!("CREATE_VP: {e}"))?;
    let page = run_page(file, offset)?;
    let (result, status) = run_vp(file, id, 0);
    fails(result, EBUSY, "a run before finalizing")?;
    if status != INVALID_PARTITION_STATE {
        return Err(format!("a run before finalizing: status {status:#x}"));
    }
    finalize(file, id)
        .0
        .map_err(|e| format!("FINALIZE_PARTITION: {e}"))?;
    for run in 1..=2 {
        let (result, status) = run_vp(file, id, 0);
        result.map_err(|e| format!("RUN_VP {run}: {e}"))?;
        if status != 0 {
            return Err(format!("run {run}: status {status:#x}"));
        }
        let kind: MessageType = page.read(offset_of!(MessageHeader, kind));
        if kind != MessageType::X64_HALT {
            return Err(format!("run {run}: exit message {kind:?}"));
        }
        let counts = counts(vp_stats(file, id, 0)?);
        if counts != (3 * run, 2 * run, run) {
            return Err(format!(
                "run {run}: dispatches, interrupted, exits {counts:?}"
            ));
        }
    }
    fails(run_vp(file, id, 1).0, ENOENT, "a run of no VP")?;
    let other = open().map_err(|e| format!("open: {e}"))?;
    fails(run_vp(&other, id, 0).0, ENOENT, "another file's run")?;
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))
}

/// `immediate_exit` stops a run before it dispatches.
pub(crate) fn immediate_exit(file: &File) -> Outcome {
    let (id, page) = running(file)?;
    page.write(IMMEDIATE_EXIT, 1u8);
    let (result, status) = run_vp(file, id, 0);
    fails(result, EINTR, "a run with immediate_exit")?;
    let counts = counts(vp_stats(file, id, 0)?);
    if (status, counts) != (0, (0, 0, 0)) {
        return Err(format!(
            "a run with immediate_exit: status {status:#x}, {counts:?}"
        ));
    }
    // hvdrv doesn't clear it: the VMM does.
    if page.read::<u8>(IMMEDIATE_EXIT) != 1 {
        return Err("RUN_VP cleared immediate_exit".into());
    }
    page.write(IMMEDIATE_EXIT, 0u8);
    let (result, _) = run_vp(file, id, 0);
    result.map_err(|e| format!("RUN_VP after immediate_exit: {e}"))?;
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))
}

/// A spinning run holds its VP, which another thread can't run or delete; a signal, even with
/// `SA_RESTART`, and `immediate_exit` each stop it with `EINTR`.
pub(crate) fn interruptions(file: &File) -> Outcome {
    let (id, page) = running(file)?;
    page.write(RAX, SPIN);
    // glibc's `signal` sets `SA_RESTART`, which doesn't restart a run.
    // SAFETY: The handler does nothing.
    unsafe { signal(SIGUSR1, on_signal) };
    let runner = AtomicU64::new(0);
    for stop in ["a signal", "immediate_exit"] {
        let before = vp_stats(file, id, 0)?.dispatches;
        let result = thread::scope(|scope| {
            let run = scope.spawn(|| {
                // SAFETY: `pthread_self` has no preconditions.
                runner.store(unsafe { pthread_self() }, Ordering::Release);
                run_vp(file, id, 0)
            });
            let spinning = wait("spinning", || {
                Ok(vp_stats(file, id, 0)?.dispatches > before || run.is_finished())
            });
            let checks = spinning.and_then(|()| {
                if run.is_finished() {
                    return Err("the run stopped by itself".into());
                }
                fails(delete_vp(file, id, 0), EBUSY, "deleting a running VP")?;
                fails(get_rip(file, id, 0).0, EBUSY, "a running VP's registers")?;
                let mut buffer = [0; 2 * uapi::PAGE_SIZE];
                let get = state(file, id, 0, XSAVE, &mut buffer, false).0;
                fails(get, EBUSY, "the state of a running VP")?;
                // A second run that the claim wrongly let in would spin for good, and joining it
                // would hang the test, so it runs on a thread of its own that the test can leave.
                let second = file.try_clone().map_err(|e| format!("dup: {e}"))?;
                let again = thread::spawn(move || run_vp(&second, id, 0).0);
                if wait("a second run", || Ok(again.is_finished())).is_err() {
                    println!("FAIL interruptions: a second run of a running VP doesn't return");
                    process::exit(1);
                }
                let result = again.join().map_err(|_| "the second run panicked")?;
                fails(result, EBUSY, "running a running VP")
            });
            if stop == "immediate_exit" {
                page.write(IMMEDIATE_EXIT, 1u8);
            }
            let stopped = wait("stopping", || {
                if stop == "a signal" {
                    // SAFETY: The thread exists until it's joined below.
                    unsafe { pthread_kill(runner.load(Ordering::Acquire), SIGUSR1) };
                }
                Ok(run.is_finished())
            });
            // A run that doesn't stop otherwise stops for `immediate_exit`. One that doesn't stop even
            // then would hang the join, and the scope's, so the test ends here instead.
            page.write(IMMEDIATE_EXIT, 1u8);
            if wait("stopping for immediate_exit", || Ok(run.is_finished())).is_err() {
                println!("FAIL interruptions: the run doesn't stop, after {stop}");
                process::exit(1);
            }
            let (result, status) = run.join().map_err(|_| "the run panicked")?;
            page.write(IMMEDIATE_EXIT, 0u8);
            checks.and(stopped)?;
            fails(result, EINTR, stop)?;
            if status != 0 {
                return Err(format!("{stop}: status {status:#x}"));
            }
            Ok(())
        });
        result.map_err(|e| format!("stopped by {stop}: {e}"))?;
    }
    page.write(RAX, 0u64);
    delete_vp(file, id, 0).map_err(|e| format!("DELETE_VP after the runs: {e}"))?;
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))
}

/// Polls `done` every 10 ms until it holds, or until the deadline.
pub(crate) fn wait(what: &str, mut done: impl FnMut() -> Result<bool, String>) -> Outcome {
    let start = Instant::now();
    while !done()? {
        if start.elapsed() > DEADLINE {
            return Err(format!("{what}: timed out"));
        }
        thread::sleep(Duration::from_millis(10));
    }
    Ok(())
}
