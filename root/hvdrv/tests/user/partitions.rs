// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The partition ioctls, `CREATE_PARTITION`, `FINALIZE_PARTITION`, and `DELETE_PARTITION`, and the
//! deposits that partitions need.

use std::{fs::File, io};

use crate::{
    EBUSY, EINVAL, ENOENT, ENOMEM, INSUFFICIENT_MEMORY, INVALID_PARTITION_STATE, Outcome, call,
    fails, hvcall::stats, open, uapi,
};

/// The most partitions that the fake hv holds: their metadata fills its pool.
const FAKE_PARTITIONS: usize = 8;
/// The pool frames that a partition's metadata takes in the fake hv.
const FAKE_PARTITION_FRAMES: u64 = 16;
/// The pages that hvdrv deposits when hv's pool is short.
const DEPOSIT_PAGES: u64 = 64;

/// Creates a partition, and returns its ID.
pub(crate) fn create(file: &File) -> Result<u64, String> {
    let mut arg = uapi::CreatePartition::default();
    call(file, uapi::CREATE_PARTITION, &mut arg).map_err(|e| format!("CREATE_PARTITION: {e}"))?;
    if arg.partition == 0 || arg.status != 0 {
        return Err(format!("CREATE_PARTITION: {arg:?}"));
    }
    Ok(arg.partition)
}

pub(crate) fn delete(file: &File, partition: u64) -> io::Result<()> {
    call(file, uapi::DELETE_PARTITION, &mut { partition })
}

/// Finalizes a partition, and returns the result and the hypercall's status.
pub(crate) fn finalize(file: &File, partition: u64) -> (io::Result<()>, u16) {
    let mut arg = uapi::Partition {
        partition,
        ..Default::default()
    };
    (call(file, uapi::FINALIZE_PARTITION, &mut arg), arg.status)
}

pub(crate) fn lifecycle(file: &File) -> Outcome {
    let id = create(file)?;
    let (result, _) = finalize(file, id);
    result.map_err(|e| format!("FINALIZE_PARTITION: {e}"))?;
    let (again, status) = finalize(file, id);
    fails(again, EBUSY, "finalizing twice")?;
    if status != INVALID_PARTITION_STATE {
        return Err(format!("finalizing twice: status {status:#x}"));
    }
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))?;
    let (gone, _) = finalize(file, id);
    fails(gone, ENOENT, "finalizing a deleted partition")?;
    fails(delete(file, id), ENOENT, "deleting twice")
}

pub(crate) fn arguments(file: &File) -> Outcome {
    // A status that an earlier call left must not survive a failure without a hypercall.
    let mut flags = uapi::CreatePartition {
        flags: 1,
        status: 0xffff,
        ..Default::default()
    };
    let result = call(file, uapi::CREATE_PARTITION, &mut flags);
    fails(result, EINVAL, "flags")?;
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

pub(crate) fn ownership(file: &File) -> Outcome {
    let id = create(file)?;
    let other = open().map_err(|e| format!("open: {e}"))?;
    fails(finalize(&other, id).0, ENOENT, "another file's finalize")?;
    fails(delete(&other, id), ENOENT, "another file's delete")?;
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))
}

/// hvdrv deposits pages when hv's pool is short, and withdraws them when the partition goes.
pub(crate) fn deposits(file: &File) -> Outcome {
    let pool = |file| stats(file).map(|stats| (stats.pool_frames, stats.pool_free));
    let before = pool(file)?;
    let id = create(file)?;
    let during = pool(file)?;
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))?;
    let after = pool(file)?;
    let deposited = (DEPOSIT_PAGES, DEPOSIT_PAGES - FAKE_PARTITION_FRAMES);
    if (before, during, after) != ((0, 0), deposited, (0, 0)) {
        return Err(format!(
            "pool frames, free: {before:?}, {during:?}, {after:?}"
        ));
    }
    Ok(())
}

/// Closing a file deletes its partitions, and withdraws the pages deposited for them, even those
/// that other partitions' metadata held when their own teardown ran.
pub(crate) fn teardown(file: &File) -> Outcome {
    for round in 0..2 {
        let other = open().map_err(|e| format!("open: {e}"))?;
        for _ in 0..FAKE_PARTITIONS {
            create(&other).map_err(|e| format!("round {round}: {e}"))?;
        }
        let mut arg = uapi::CreatePartition::default();
        let result = call(&other, uapi::CREATE_PARTITION, &mut arg);
        fails(result, ENOMEM, "a partition beyond the fake hv's capacity")?;
        if arg.status != INSUFFICIENT_MEMORY {
            return Err(format!("beyond the capacity: status {:#x}", arg.status));
        }
        drop(other);
        let stats = stats(file)?;
        if (stats.partitions, stats.pool_frames) != (0, 0) {
            return Err(format!("round {round}, after closing: {stats:?}"));
        }
    }
    Ok(())
}
