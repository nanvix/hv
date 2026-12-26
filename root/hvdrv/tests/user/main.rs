// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hvdrv's user-space test (docs/hvdrv.md, "Testing"). It drives `/dev/hv`'s ioctls on a root
//! without hv, against hvdrv's test build, whose fake hv (`tests/fake_hv.rs`) answers them. With
//! no argument, it runs every case; with `no-open`, it checks that opening `/dev/hv` fails with
//! `EPERM`, as it must for a caller without `CAP_SYS_ADMIN`; with
//! `stress [--fake] [--no-hotplug] [--pin] [seconds]`, it runs the run-loop stress test
//! (`stress.rs`) against hv, or the fake hv, for 60 seconds or `seconds`, without CPU hotplug or
//! migrations if asked; with `cookies [--fake]` or `unpaired [--fake]`, it runs the cases of the
//! partitions' core-scheduling cookies (`cookies.rs`) instead, against hv, or the fake hv.

use std::{
    env,
    ffi::{c_int, c_ulong},
    fs::{File, OpenOptions},
    io,
    os::fd::AsRawFd,
    process::ExitCode,
    sync::atomic::Ordering,
};

use hv_abi::discovery::{FastPaths, Features};

#[allow(dead_code, unused_attributes)]
#[path = "../../../../crates/hv-abi/src/lib.rs"]
mod hv_abi;
#[allow(dead_code, unused_attributes)]
#[path = "../../uapi/src/lib.rs"]
mod uapi;

mod cookies;
mod halts;
mod hvcall;
mod memory;
mod partitions;
mod run;
mod state;
mod stress;
mod vps;

unsafe extern "C" {
    fn ioctl(fd: c_int, request: c_ulong, ...) -> c_int;
}

const EPERM: i32 = 1;
const ENOENT: i32 = 2;
const EINTR: i32 = 4;
const ENOMEM: i32 = 12;
const EFAULT: i32 = 14;
const EBUSY: i32 = 16;
const EEXIST: i32 = 17;
const EINVAL: i32 = 22;
const ENOTTY: i32 = 25;
const ENOSPC: i32 = 28;

/// hv's `INVALID_PARTITION_STATE`, `INSUFFICIENT_MEMORY`, and `NO_RESOURCES` statuses.
const INVALID_PARTITION_STATE: u16 = 0x0007;
const INSUFFICIENT_MEMORY: u16 = 0x000b;
const NO_RESOURCES: u16 = 0x001d;

/// What `GET_INFO` reports for the fake hv, which offers stage B.
const FAKE_INFO: uapi::Info = uapi::Info {
    version: uapi::VERSION,
    abi_version: 0,
    features: Features::APIC.0
        | Features::HELD_EVENTS.0
        | Features::APIC_FREQUENCY.0
        | Features::LATCHED_INIT_SIPI.0,
    max_vps: 8,
    gpa_width: 40,
    max_partitions: 9,
    tsc_frequency: 1_000_000_000,
};

/// What `GET_INFO_EX` reports for the fake hv: the fast paths that it claims, the hypercall page and
/// IPIs.
const FAKE_INFO_EX: uapi::InfoEx = uapi::InfoEx {
    fast_paths: FastPaths::HYPERCALL_PAGE.0 | FastPaths::IPI.0,
    reserved: [0; 7],
};

/// A case's result: why it failed, if it did.
type Outcome = Result<(), String>;

/// A case's name, and its test.
type Case = (&'static str, fn(&File) -> Outcome);

/// The cases, in the order they run. Each leaves no partition behind.
const CASES: [Case; 31] = [
    ("info", info),
    ("unknown-ioctls", unknown_ioctls),
    ("partitions", partitions::lifecycle),
    ("partition-arguments", partitions::arguments),
    ("partition-ownership", partitions::ownership),
    ("deposits", partitions::deposits),
    ("partition-teardown", partitions::teardown),
    ("memory", memory::lifecycle),
    ("memory-large-pages", memory::large_pages),
    ("memory-unmapping", memory::unmapping),
    ("memory-arguments", memory::arguments),
    ("memory-read-only", memory::read_only),
    ("memory-rollback", memory::rollback),
    ("vps", vps::lifecycle),
    ("vp-mappings", vps::mappings),
    ("vp-file-lifetime", vps::file_lifetime),
    ("vp-state", state::lifecycle),
    ("vp-state-arguments", state::arguments),
    ("run", run::lifecycle),
    ("run-immediate-exit", run::immediate_exit),
    ("run-interruptions", run::interruptions),
    ("halt-partitions", halts::partitions),
    ("halt-wakes", halts::wakes),
    ("halt-timer", halts::timer),
    ("tick-pace", halts::pace),
    ("halt-virtual-interrupts", halts::virtual_interrupts),
    ("hvcall-counters", hvcall::counters),
    ("hvcall-properties", hvcall::properties),
    ("hvcall-log", hvcall::log),
    ("hvcall-arguments", hvcall::arguments),
    ("hvcall-vps", hvcall::vps),
];

fn open() -> io::Result<File> {
    OpenOptions::new().read(true).write(true).open(uapi::DEVICE)
}

/// Makes the ioctl `request`, whose argument is `arg`.
fn call<T>(file: &File, request: u32, arg: &mut T) -> io::Result<()> {
    // SAFETY: `arg` is valid for reads and writes of a `T`, as large as `request` says.
    let result = unsafe { ioctl(file.as_raw_fd(), request.into(), core::ptr::from_mut(arg)) };
    if result < 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

/// Checks that `result` is a failure with `errno`.
fn fails(result: io::Result<()>, errno: i32, what: &str) -> Outcome {
    match result {
        Err(error) if error.raw_os_error() == Some(errno) => Ok(()),
        other => Err(format!("{what}: {other:?}, not errno {errno}")),
    }
}

fn info(file: &File) -> Outcome {
    let mut info = uapi::Info::default();
    call(file, uapi::GET_INFO, &mut info).map_err(|error| format!("GET_INFO: {error}"))?;
    if info != FAKE_INFO {
        return Err(format!("GET_INFO: {info:?}"));
    }
    // The output's reserved fields are zero, whatever the argument held.
    let mut ex = uapi::InfoEx {
        fast_paths: 0,
        reserved: [u32::MAX; 7],
    };
    call(file, uapi::GET_INFO_EX, &mut ex).map_err(|error| format!("GET_INFO_EX: {error}"))?;
    if ex != FAKE_INFO_EX {
        return Err(format!("GET_INFO_EX: {ex:?}"));
    }
    Ok(())
}

fn unknown_ioctls(file: &File) -> Outcome {
    let mut arg = [0u64; 8];
    let unused = (uapi::GET_INFO & !0xff) | 0x7f;
    fails(call(file, unused, &mut arg), ENOTTY, "an unused number")?;
    let resized = (uapi::GET_INFO & !(0x3fff << 16)) | (8 << 16);
    let result = call(file, resized, &mut arg);
    fails(result, ENOTTY, "GET_INFO with 8 bytes")
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    if args.get(1).map(String::as_str) == Some("stress") {
        let flag = |name: &str| args.iter().any(|arg| arg == name);
        let seconds = args.iter().skip(2).find_map(|arg| arg.parse().ok());
        let options = stress::Options {
            fake: flag("--fake"),
            hotplug: !flag("--no-hotplug"),
            pin: flag("--pin"),
            seconds: seconds.unwrap_or(60),
        };
        return match stress::stress(&options) {
            Ok(()) => {
                println!("stress: PASS");
                ExitCode::SUCCESS
            }
            Err(error) => {
                println!("stress: FAIL: {error}");
                ExitCode::FAILURE
            }
        };
    }
    if args.get(1).map(String::as_str) == Some("no-open") {
        return match fails(open().map(drop), EPERM, "open") {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                println!("FAIL no-open: {error}");
                ExitCode::FAILURE
            }
        };
    }
    let file = match open() {
        Ok(file) => file,
        Err(error) => {
            println!("FAIL: can't open {}: {error}", uapi::DEVICE);
            return ExitCode::FAILURE;
        }
    };
    let fake = args.iter().any(|arg| arg == "--fake");
    cookies::FAKE.store(fake, Ordering::Relaxed);
    let cases: &[Case] = match args.get(1).map(String::as_str) {
        Some("cookies") => &cookies::CASES,
        Some("unpaired") => &cookies::UNPAIRED,
        _ => &CASES,
    };
    let mut failed = 0;
    for (name, case) in cases {
        match case(&file) {
            Ok(()) => println!("PASS {name}"),
            Err(error) => {
                println!("FAIL {name}: {error}");
                failed += 1;
            }
        }
    }
    println!("{} of {} cases passed", cases.len() - failed, cases.len());
    if failed > 0 {
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
