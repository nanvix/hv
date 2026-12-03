// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hvdrv's user-space test (docs/hvdrv.md, "Testing"). It drives `/dev/hv`'s ioctls on a root
//! without hv, against hvdrv's test build, whose fake hv (`tests/fake_hv.rs`) answers them. With
//! no argument, it runs every case; with `no-open`, it checks that opening `/dev/hv` fails with
//! `EPERM`, as it must for a caller without `CAP_SYS_ADMIN`.

use std::{
    env,
    ffi::{c_int, c_ulong},
    fs::{File, OpenOptions},
    io,
    os::fd::AsRawFd,
    process::ExitCode,
};

#[allow(dead_code, unused_attributes)]
#[path = "../uapi/src/lib.rs"]
mod uapi;

unsafe extern "C" {
    fn ioctl(fd: c_int, request: c_ulong, ...) -> c_int;
}

const EPERM: i32 = 1;
const ENOENT: i32 = 2;
const ENOMEM: i32 = 12;
const EBUSY: i32 = 16;
const EINVAL: i32 = 22;
const ENOTTY: i32 = 25;

/// hv's `INVALID_PARTITION_STATE` and `INSUFFICIENT_MEMORY` statuses.
const INVALID_PARTITION_STATE: u16 = 0x0007;
const INSUFFICIENT_MEMORY: u16 = 0x000b;

/// The most partitions that the fake hv holds.
const FAKE_PARTITIONS: usize = 8;

/// What `GET_INFO` reports for the fake hv.
const FAKE_INFO: uapi::Info = uapi::Info {
    version: uapi::VERSION,
    abi_version: 0,
    features: 0,
    max_vps: 8,
    gpa_width: 40,
    reserved: 0,
    tsc_frequency: 1_000_000_000,
};

/// A case's result: why it failed, if it did.
type Outcome = Result<(), String>;

/// A case's name, and its test.
type Case = (&'static str, fn(&File) -> Outcome);

/// The cases, in the order they run. Each leaves no partition behind.
const CASES: [Case; 6] = [
    ("info", info),
    ("unknown-ioctls", unknown_ioctls),
    ("partitions", partitions),
    ("partition-arguments", partition_arguments),
    ("partition-ownership", partition_ownership),
    ("partition-teardown", partition_teardown),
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
    Ok(())
}

fn unknown_ioctls(file: &File) -> Outcome {
    let mut arg = [0u64; 8];
    let unused = (uapi::GET_INFO & !0xff) | 0x7f;
    fails(call(file, unused, &mut arg), ENOTTY, "an unused number")?;
    let resized = (uapi::GET_INFO & !(0x3fff << 16)) | (8 << 16);
    fails(
        call(file, resized, &mut arg),
        ENOTTY,
        "GET_INFO with 8 bytes",
    )
}

/// Creates a partition, and returns its ID.
fn create(file: &File) -> Result<u64, String> {
    let mut arg = uapi::CreatePartition::default();
    call(file, uapi::CREATE_PARTITION, &mut arg).map_err(|e| format!("CREATE_PARTITION: {e}"))?;
    if arg.partition == 0 || arg.status != 0 {
        return Err(format!("CREATE_PARTITION: {arg:?}"));
    }
    Ok(arg.partition)
}

fn delete(file: &File, partition: u64) -> io::Result<()> {
    call(file, uapi::DELETE_PARTITION, &mut { partition })
}

/// Finalizes a partition, and returns the result and the hypercall's status.
fn finalize(file: &File, partition: u64) -> (io::Result<()>, u16) {
    let mut arg = uapi::Partition {
        partition,
        ..Default::default()
    };
    (call(file, uapi::FINALIZE_PARTITION, &mut arg), arg.status)
}

fn partitions(file: &File) -> Outcome {
    let id = create(file)?;
    finalize(file, id)
        .0
        .map_err(|e| format!("FINALIZE_PARTITION: {e}"))?;
    let (again, status) = finalize(file, id);
    fails(again, EBUSY, "finalizing twice")?;
    if status != INVALID_PARTITION_STATE {
        return Err(format!("finalizing twice: status {status:#x}"));
    }
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))?;
    fails(
        finalize(file, id).0,
        ENOENT,
        "finalizing a deleted partition",
    )?;
    fails(delete(file, id), ENOENT, "deleting twice")
}

fn partition_arguments(file: &File) -> Outcome {
    // A status that an earlier call left must not survive a failure without a hypercall.
    let mut flags = uapi::CreatePartition {
        flags: 1,
        status: 0xffff,
        ..Default::default()
    };
    fails(
        call(file, uapi::CREATE_PARTITION, &mut flags),
        EINVAL,
        "flags",
    )?;
    let mut reserved = uapi::CreatePartition {
        reserved: [0, 1, 0],
        ..Default::default()
    };
    let result = call(file, uapi::CREATE_PARTITION, &mut reserved);
    fails(result, EINVAL, "a reserved field")?;
    let id = create(file)?;
    let mut finalize = uapi::Partition {
        partition: id,
        reserved: [1, 0, 0],
        status: 0xffff,
    };
    let result = call(file, uapi::FINALIZE_PARTITION, &mut finalize);
    fails(result, EINVAL, "finalizing with a reserved field")?;
    if (flags.status, finalize.status) != (0, 0) {
        return Err(format!(
            "statuses after argument errors: {:#x}, {:#x}",
            flags.status, finalize.status
        ));
    }
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))
}

fn partition_ownership(file: &File) -> Outcome {
    let id = create(file)?;
    let other = open().map_err(|e| format!("open: {e}"))?;
    fails(finalize(&other, id).0, ENOENT, "another file's finalize")?;
    fails(delete(&other, id), ENOENT, "another file's delete")?;
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))
}

/// Closing a file deletes its partitions: the fake hv's capacity is free again.
fn partition_teardown(_: &File) -> Outcome {
    for round in 0..2 {
        let file = open().map_err(|e| format!("open: {e}"))?;
        for _ in 0..FAKE_PARTITIONS {
            create(&file).map_err(|e| format!("round {round}: {e}"))?;
        }
        let mut arg = uapi::CreatePartition::default();
        let result = call(&file, uapi::CREATE_PARTITION, &mut arg);
        fails(result, ENOMEM, "a partition beyond the fake hv's capacity")?;
        if arg.status != INSUFFICIENT_MEMORY {
            return Err(format!("beyond the capacity: status {:#x}", arg.status));
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    if env::args().nth(1).as_deref() == Some("no-open") {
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
    let mut failed = 0;
    for (name, case) in CASES {
        match case(&file) {
            Ok(()) => println!("PASS {name}"),
            Err(error) => {
                println!("FAIL {name}: {error}");
                failed += 1;
            }
        }
    }
    println!("{} of {} cases passed", CASES.len() - failed, CASES.len());
    if failed > 0 {
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
