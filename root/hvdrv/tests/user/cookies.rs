// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The partitions' core-scheduling cookies (docs/hvdrv.md, "SMT siblings"):
//! `hvdrv-test cookies [--fake]` runs these cases against hv, or the fake hv, on a root that has
//! SMT siblings online. Their VPs spin, as the stress test's do. The last case takes the siblings
//! offline and back. `hvdrv-test unpaired [--fake]` runs the case for a root where the kernel
//! doesn't pair one core's threads, as where the firmware's SRAT puts them on two NUMA nodes.

use std::{
    ffi::{c_int, c_ulong},
    fmt::Debug,
    fs::{self, File},
    io, process,
    sync::atomic::{AtomicBool, AtomicI32, Ordering},
    thread,
};

use crate::{
    Case, EINTR, EPERM, Outcome, fails,
    hvcall::{stats, vp_stats},
    memory::Memory,
    open,
    partitions::{delete, finalize, try_create},
    run::{IMMEDIATE_EXIT, run_vp, wait},
    stress::{affinity, guest},
    vps::{RunPage, create_vp, run_page},
};

unsafe extern "C" {
    fn prctl(option: c_int, command: c_ulong, pid: c_ulong, scope: c_ulong, id: c_ulong) -> c_int;
    fn gettid() -> c_int;
}

const PR_SCHED_CORE: c_int = 62;
const PR_SCHED_CORE_GET: c_ulong = 0;
const PR_SCHED_CORE_CREATE: c_ulong = 1;
const PR_SCHED_CORE_SHARE_FROM: c_ulong = 3;

/// How many cookies `reuse` takes until one has an old one's number: Linux's allocator hands out
/// the last freed number first, so it's one of the first ones.
const REUSE_TRIES: u32 = 10_000;

/// Whether the cases run against the fake hv.
pub(crate) static FAKE: AtomicBool = AtomicBool::new(false);

pub(crate) const CASES: [Case; 4] = [
    ("cookies-partitions", partitions),
    ("cookies-reuse", reuse),
    ("cookies-runs", runs),
    ("cookies-siblings", siblings),
];

pub(crate) const UNPAIRED: [Case; 1] = [("cookies-unpaired", unpaired)];

/// Gives the calling thread, and so the threads that it starts, a cookie that no partition has,
/// where the root has siblings online: each partition needs one of its own there. A thread keeps it
/// until the test exits, since Linux gives a cookie's number again once no thread has it, and a
/// partition may still have it then.
pub(crate) fn fresh() -> io::Result<()> {
    if smt("active").is_ok_and(|active| active == "1") {
        core_sched(PR_SCHED_CORE_CREATE, 0, 0)?;
        thread::spawn(|| {
            loop {
                thread::park();
            }
        });
    }
    Ok(())
}

/// The root's `smt/active` or `smt/control`.
fn smt(file: &str) -> io::Result<String> {
    let value = fs::read_to_string(format!("/sys/devices/system/cpu/smt/{file}"))?;
    Ok(value.trim().into())
}

fn control(state: &str) -> Outcome {
    fs::write("/sys/devices/system/cpu/smt/control", state)
        .map_err(|e| format!("smt/control={state}: {e}"))
}

/// `PR_SCHED_CORE`, for thread `tid` alone, or the calling thread for 0.
fn core_sched(command: c_ulong, tid: c_int, id: c_ulong) -> io::Result<()> {
    // SAFETY: Only `PR_SCHED_CORE_GET` takes an address, which `cookie` gives it.
    if unsafe { prctl(PR_SCHED_CORE, command, tid as c_ulong, 0, id) } != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

/// The ID that Linux shows for the calling thread's cookie, a hash of its number: 0 for none.
fn cookie() -> Result<u64, String> {
    let mut id = 0u64;
    core_sched(PR_SCHED_CORE_GET, 0, (&raw mut id).addr() as c_ulong)
        .map_err(|e| format!("PR_SCHED_CORE_GET: {e}"))?;
    Ok(id)
}

/// Gives thread `tid`, or the calling thread for 0, a cookie of its own.
fn give(tid: c_int) -> Outcome {
    core_sched(PR_SCHED_CORE_CREATE, tid, 0).map_err(|e| format!("PR_SCHED_CORE_CREATE: {e}"))
}

/// Takes the calling thread's cookie away: it shares that of process 1, which has none.
fn no_cookie() -> Outcome {
    core_sched(PR_SCHED_CORE_SHARE_FROM, 1, 0)
        .map_err(|e| format!("PR_SCHED_CORE_SHARE_FROM: {e}"))?;
    expect(cookie()?, 0, "the cookie of a thread that should have none")
}

fn expect<T: Debug + PartialEq>(got: T, want: T, what: &str) -> Outcome {
    if got != want {
        return Err(format!("{what}: {got:?}, not {want:?}"));
    }
    Ok(())
}

/// Checks that hvdrv refuses the calling thread a partition before it asks hv for one.
fn refused(file: &File, what: &str) -> Outcome {
    let before = stats(file)?.partitions;
    let (result, _, status) = try_create(file);
    fails(result, EPERM, what)?;
    expect((status, stats(file)?.partitions), (0, before), what)
}

fn created(file: &File, what: &str) -> Result<u64, String> {
    let (result, id, _) = try_create(file);
    result.map_err(|e| format!("CREATE_PARTITION {what}: {e}"))?;
    Ok(id)
}

fn deleted(file: &File, partition: u64) -> Outcome {
    delete(file, partition).map_err(|e| format!("DELETE_PARTITION: {e}"))
}

/// A thread without a cookie gets no partition, and neither does one with another partition's, even
/// through another file, until that partition goes.
fn partitions(file: &File) -> Outcome {
    no_cookie()?;
    refused(file, "a thread without a cookie")?;
    give(0)?;
    let first = created(file, "with a cookie")?;
    refused(file, "a thread with a partition's cookie")?;
    let other = open().map_err(|e| format!("open: {e}"))?;
    refused(&other, "a thread with another file's partition's cookie")?;
    deleted(file, first)?;
    let again = created(&other, "once the cookie's partition is gone")?;
    deleted(&other, again)
}

/// While a partition has a cookie's number, a thread to which Linux gives the number again gets no
/// partition.
fn reuse(file: &File) -> Outcome {
    give(0)?;
    let (old, first) = (cookie()?, created(file, "with a cookie")?);
    let mut tries = 0;
    loop {
        give(0)?;
        if cookie()? == old {
            break;
        }
        tries += 1;
        if tries == REUSE_TRIES {
            return Err(format!("none of {tries} new cookies has the old number"));
        }
    }
    refused(file, "a thread with a partition's old number")?;
    deleted(file, first)?;
    let second = created(file, "under the number, once its partition is gone")?;
    deleted(file, second)
}

/// Only threads with the partition's cookie, such as those that its creator starts, run its VPs,
/// and only for as long as they have it.
fn runs(file: &File) -> Outcome {
    give(0)?;
    let guest = Guest::new(file)?;
    let (go_on, refused) = (|_| Ok(()), (Some(EPERM), false));
    let stop = |_| {
        guest.page.write(IMMEDIATE_EXIT, 1u8);
        Ok(())
    };
    let own = guest.run(|| Ok(()), stop)?;
    expect(own, (Some(EINTR), true), "under the partition's cookie")?;
    expect(guest.run(no_cookie, go_on)?, refused, "without a cookie")?;
    let another = guest.run(|| give(0), go_on)?;
    expect(another, refused, "under another cookie")?;
    let changed = guest.run(|| Ok(()), give)?;
    expect(changed, (Some(EPERM), true), "once the cookie changes")?;
    guest.delete()
}

/// While no core has two threads online, a partition needs no cookie; without one, it runs until a
/// core has.
fn siblings(file: &File) -> Outcome {
    no_cookie()?;
    runs_while_offline(file, control)?;
    refused(file, "a thread without a cookie, once siblings are back")
}

/// While the kernel doesn't pair two online threads of a core, a thread gets no partition, even
/// with a cookie; with one of the two offline, it does, which runs until that CPU is back.
fn unpaired(file: &File) -> Outcome {
    let online = format!("/sys/devices/system/cpu/cpu{}/online", unpaired_cpu()?);
    give(0)?;
    refused(file, "a thread with a cookie")?;
    runs_while_offline(file, |state| {
        let value = if state == "on" { "1" } else { "0" };
        fs::write(&online, value).map_err(|e| format!("{online}={value}: {e}"))
    })?;
    give(0)?;
    refused(file, "a thread with a cookie, once the CPU is back")
}

/// Creates a partition while `set("off")` keeps CPUs offline, and checks that it runs until
/// `set("on")` brings them back.
fn runs_while_offline(file: &File, set: impl Fn(&str) -> Outcome) -> Outcome {
    set("off")?;
    let result = Guest::new(file).and_then(|guest| {
        let run = guest.run(|| Ok(()), |_| set("on"))?;
        expect(run, (Some(EPERM), true), "once the CPUs are back")?;
        guest.delete()
    });
    set("on")?;
    result
}

/// The first online CPU that's a thread of an earlier one's core, but not in its sibling mask.
fn unpaired_cpu() -> Result<usize, String> {
    let read = |cpu: usize, file: &str| {
        fs::read_to_string(format!("/sys/devices/system/cpu/cpu{cpu}/topology/{file}"))
            .map_err(|e| format!("CPU {cpu}'s {file}: {e}"))
    };
    let mut earlier = Vec::new();
    for cpu in affinity().map_err(|e| format!("sched_getaffinity: {e}"))? {
        let core = [
            read(cpu, "physical_package_id")?,
            read(cpu, "die_id")?,
            read(cpu, "core_id")?,
        ];
        let siblings = read(cpu, "thread_siblings_list")?;
        if (earlier.iter()).any(|(other, list)| *other == core && *list != siblings) {
            return Ok(cpu);
        }
        earlier.push((core, siblings));
    }
    Err("the kernel pairs every core's threads".into())
}

/// A finalized partition that the calling thread created, whose VP 0 spins.
struct Guest<'a> {
    file: &'a File,
    id: u64,
    page: RunPage,
    _memory: Option<Memory>,
}

impl<'a> Guest<'a> {
    fn new(file: &'a File) -> Result<Self, String> {
        let id = created(file, "for a VP")?;
        let (result, offset, _) = create_vp(file, id, 0);
        result.map_err(|e| format!("CREATE_VP: {e}"))?;
        let page = run_page(file, offset)?;
        let fake = FAKE.load(Ordering::Relaxed);
        let memory = guest(file, id, std::slice::from_ref(&page), fake)?;
        let (result, _) = finalize(file, id);
        result.map_err(|e| format!("FINALIZE_PARTITION: {e}"))?;
        Ok(Self {
            file,
            id,
            page,
            _memory: memory,
        })
    }

    /// Runs the VP on a new thread, which `prepare`s first; once the VP spins, `act` gets that
    /// thread's ID. Returns the errno with which the run ended, which it must within the deadline,
    /// and whether hvdrv dispatched the VP.
    fn run(
        &self,
        prepare: impl FnOnce() -> Outcome + Send,
        act: impl FnOnce(c_int) -> Outcome,
    ) -> Result<(Option<i32>, bool), String> {
        let (file, id, tid) = (self.file, self.id, AtomicI32::new(0));
        let dispatches = || vp_stats(file, id, 0).map(|stats| stats.dispatches);
        let before = dispatches()?;
        self.page.write(IMMEDIATE_EXIT, 0u8);
        thread::scope(|scope| {
            let runner = scope.spawn(|| {
                prepare()?;
                // SAFETY: `gettid` has no preconditions.
                tid.store(unsafe { gettid() }, Ordering::Release);
                Ok::<_, String>(run_vp(file, id, 0).0)
            });
            let spins = wait("a dispatch, or the run's end", || {
                Ok(dispatches()? > before || runner.is_finished())
            });
            let acted = spins.and_then(|()| match dispatches()? > before {
                true => act(tid.load(Ordering::Acquire)),
                false => Ok(()),
            });
            let ended = wait("the run's end", || Ok(runner.is_finished()));
            // A run that goes on stops for `immediate_exit`. One that doesn't even then would hang
            // the join, and the scope's, so the test ends here instead.
            self.page.write(IMMEDIATE_EXIT, 1u8);
            if wait("immediate_exit", || Ok(runner.is_finished())).is_err() {
                println!("FAIL cookies: the run doesn't stop for immediate_exit");
                process::exit(1);
            }
            let result = runner.join().map_err(|_| "the run panicked")??;
            acted.and(ended)?;
            let errno = result.err().and_then(|error| error.raw_os_error());
            Ok((errno, dispatches()? > before))
        })
    }

    fn delete(self) -> Outcome {
        drop(self.page);
        deleted(self.file, self.id)
    }
}
