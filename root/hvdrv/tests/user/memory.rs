// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The memory ioctls: `MAP_GPA` and `UNMAP_GPA`.

use std::{
    ffi::{c_int, c_void},
    fs::File,
    io,
    mem::offset_of,
    os::fd::AsRawFd,
    ptr,
};

use crate::{
    EEXIST, EFAULT, EINVAL, ENOENT, ENOMEM, INSUFFICIENT_MEMORY, Outcome, call, fails,
    hv_abi::{hypercall::Status, memory::Access},
    hvcall::stats,
    ioctl, open,
    partitions::{create, delete},
    uapi,
};

unsafe extern "C" {
    pub(crate) fn mmap(
        addr: *mut c_void,
        len: usize,
        prot: c_int,
        flags: c_int,
        fd: c_int,
        off: i64,
    ) -> *mut c_void;
    pub(crate) fn munmap(addr: *mut c_void, len: usize) -> c_int;
    fn madvise(addr: *mut c_void, len: usize, advice: c_int) -> c_int;
    fn mprotect(addr: *mut c_void, len: usize, prot: c_int) -> c_int;
}

pub(crate) const PROT_READ: c_int = 1;
pub(crate) const PROT_WRITE: c_int = 2;
pub(crate) const MAP_PRIVATE: c_int = 0x02;
const MAP_ANONYMOUS: c_int = 0x20;
const MAP_HUGETLB: c_int = 0x40000;
/// 2 MiB huge pages, whatever the system's default size: log2 of the size, from `MAP_HUGE_SHIFT`.
const MAP_HUGE_2MB: c_int = 21 << 26;
const MADV_NOHUGEPAGE: c_int = 15;

const MIB: u64 = 1 << 20;
const PAGE: u64 = 4096;
/// A status that no call returns, which the helpers' arguments start with, as if an earlier call
/// had left it: a status that a check reads is then hvdrv's, its zeroing included.
pub(crate) const STALE: u16 = 0xffff;
/// The pages that hvdrv deposits at a time, the pool frames that a partition's metadata takes in
/// the fake hv, and those of the table of each 2 MiB guest chunk that holds 4 KiB mappings.
const DEPOSIT_PAGES: u64 = 64;
const PARTITION_FRAMES: u64 = 16;
const TABLE_FRAMES: u64 = 16;

/// Memory of the test's, from `mmap`.
pub(crate) struct Memory {
    address: *mut c_void,
    size: usize,
}

impl Memory {
    /// Anonymous memory with the protection `prot`, and the `mmap` flags `flags` too.
    fn new(size: u64, prot: c_int, flags: c_int) -> Result<Self, String> {
        let size = size as usize;
        let flags = flags | MAP_PRIVATE | MAP_ANONYMOUS;
        // SAFETY: A new anonymous mapping aliases nothing.
        let address = unsafe { mmap(ptr::null_mut(), size, prot, flags, -1, 0) };
        if address.addr() == usize::MAX {
            return Err(format!("mmap: {}", io::Error::last_os_error()));
        }
        Ok(Self { address, size })
    }

    /// Writable memory of 4 KiB pages: no transparent huge pages.
    pub(crate) fn small(size: u64) -> Result<Self, String> {
        let memory = Self::new(size, PROT_READ | PROT_WRITE, 0)?;
        // SAFETY: The range is the mapping's.
        if unsafe { madvise(memory.address, memory.size, MADV_NOHUGEPAGE) } != 0 {
            return Err(format!("madvise: {}", io::Error::last_os_error()));
        }
        Ok(memory)
    }

    /// Writable memory of 2 MiB huge pages, from the ones that `tests/check.sh` reserves.
    fn huge(size: u64) -> Result<Self, String> {
        Self::new(size, PROT_READ | PROT_WRITE, MAP_HUGETLB | MAP_HUGE_2MB)
    }

    pub(crate) fn address(&self) -> u64 {
        self.address.addr() as u64
    }

    /// Writes `bytes` at byte `offset`, which the memory has room for.
    pub(crate) fn write(&self, offset: usize, bytes: &[u8]) {
        assert!(offset + bytes.len() <= self.size);
        // SAFETY: The memory is writable, and has room for the bytes.
        unsafe {
            ptr::copy_nonoverlapping(
                bytes.as_ptr(),
                self.address.cast::<u8>().add(offset),
                bytes.len(),
            )
        };
    }
}

impl Drop for Memory {
    fn drop(&mut self) {
        // SAFETY: The range is the mapping's, which nothing uses anymore.
        unsafe { munmap(self.address, self.size) };
    }
}

/// Maps the `size` bytes of memory at `address` to the guest from `guest`, readable and writable;
/// returns the result and the failed call's status.
fn map(file: &File, partition: u64, guest: u64, address: u64, size: u64) -> (io::Result<()>, u16) {
    let mut arg = uapi::MapGpa {
        partition,
        guest_address: guest,
        user_address: address,
        size,
        access: (Access::READ.0 | Access::WRITE.0) as u32,
        status: STALE,
        ..Default::default()
    };
    (call(file, uapi::MAP_GPA, &mut arg), arg.status)
}

/// Maps as [`map`] does, from an argument that starts in a read-only page, as a VMM's may: only its
/// fields from `access` on, `status` among them, are in the writable page after it. hvdrv writes
/// nothing of it back but a failed call's status, so the call ends as it would with a writable
/// argument.
fn map_read_only(
    file: &File,
    partition: u64,
    guest: u64,
    address: u64,
    size: u64,
) -> Result<(io::Result<()>, u16), String> {
    let arg = uapi::MapGpa {
        partition,
        guest_address: guest,
        user_address: address,
        size,
        access: (Access::READ.0 | Access::WRITE.0) as u32,
        ..Default::default()
    };
    let read_only = offset_of!(uapi::MapGpa, access);
    let (result, arg) = call_read_only(file, uapi::MAP_GPA, arg, read_only)?;
    Ok((result, arg.status))
}

/// Makes ioctl `request` with `arg` where its first `read_only` bytes end a read-only page, and the
/// rest starts a writable one, as a VMM's argument may be; `read_only` keeps the argument aligned.
/// Returns the result, and the argument as the ioctl left it.
pub(crate) fn call_read_only<T>(
    file: &File,
    request: u32,
    arg: T,
    read_only: usize,
) -> Result<(io::Result<()>, T), String> {
    let memory = Memory::small(2 * PAGE)?;
    let offset = PAGE as usize - read_only;
    let at: *mut T = memory.address.wrapping_byte_add(offset).cast();
    // SAFETY: The argument is in the test's memory, aligned, and nothing else uses it.
    unsafe { at.write(arg) };
    // SAFETY: The page is the test's.
    if unsafe { mprotect(memory.address, PAGE as usize, PROT_READ) } != 0 {
        return Err(format!("mprotect: {}", io::Error::last_os_error()));
    }
    // SAFETY: `at` is valid for reads of a `T`, as large as `request` says.
    let result = match unsafe { ioctl(file.as_raw_fd(), request.into(), at) } {
        0.. => Ok(()),
        _ => Err(io::Error::last_os_error()),
    };
    // SAFETY: The argument is readable, and the ioctl is over.
    Ok((result, unsafe { at.read() }))
}

/// Unmaps the mappings in the `size` bytes of guest memory from `guest`; returns the result and
/// the failed call's status.
fn unmap(file: &File, partition: u64, guest: u64, size: u64) -> (io::Result<()>, u16) {
    let mut arg = uapi::UnmapGpa {
        partition,
        guest_address: guest,
        size,
        status: STALE,
        ..Default::default()
    };
    (call(file, uapi::UNMAP_GPA, &mut arg), arg.status)
}

/// The frames in the fake hv's pool, and how many are free.
fn pool(file: &File) -> Result<(u64, u64), String> {
    let stats = stats(file)?;
    Ok((stats.pool_frames, stats.pool_free))
}

/// Mapping, from an argument partly in read-only memory, and with deposits from a rep in the middle
/// of a call; overlaps, and memory that's mapped already; a map that fails after a whole batch; and
/// teardown with memory mapped. Each mapping starts 4 KiB into a 2 MiB chunk and covers part of the
/// next, so it maps 4 KiB pages, whose tables take the fake hv's pool frames: one table per chunk.
pub(crate) fn lifecycle(file: &File) -> Outcome {
    let id = create(file)?;
    let (low, high) = (Memory::small(2 * MIB)?, Memory::small(2 * MIB)?);
    // The partition's creation deposited 64 pages.
    let free = DEPOSIT_PAGES - PARTITION_FRAMES;
    let (result, _) = map_read_only(file, id, PAGE, low.address(), 2 * MIB)?;
    result.map_err(|e| format!("MAP_GPA from a read-only page: {e}"))?;
    let mapped = (DEPOSIT_PAGES, free - 2 * TABLE_FRAMES);
    if pool(file)? != mapped {
        return Err(format!("mapped: {:?}", pool(file)?));
    }
    let (result, status) = map(file, id, MIB, high.address(), 2 * MIB);
    fails(result, EEXIST, "an overlapping mapping")?;
    if status != 0 {
        return Err(format!("an overlapping mapping: status {status:#x}"));
    }
    // hv maps a root frame only once: the same memory at other guest pages fails at its first rep.
    // The failed call's status reaches an argument that's partly read-only too.
    let (result, status) = map_read_only(file, id, 8 * MIB, low.address(), 2 * MIB)?;
    fails(result, EEXIST, "a second mapping of the same memory")?;
    if status != Status::OBJECT_IN_USE.0 {
        return Err(format!("a second mapping: status {status:#x}"));
    }
    // The pool's last free frames take the next chunk's table, and the call after it needs a
    // deposit at its third rep, which starts the chunk after.
    let (result, _) = map(file, id, 4 * MIB + PAGE, high.address(), 2 * MIB);
    result.map_err(|e| format!("MAP_GPA with a deposit: {e}"))?;
    let mapped = (
        2 * DEPOSIT_PAGES,
        2 * DEPOSIT_PAGES - PARTITION_FRAMES - 4 * TABLE_FRAMES,
    );
    if pool(file)? != mapped {
        return Err(format!("mapped with a deposit: {:?}", pool(file)?));
    }
    // A map past the fake hv's 16 MiB of guest pages fails in its second batch, after its first
    // mapped 509 pages: hvdrv unmaps them, so their chunk's table goes back to the pool, and the
    // same pages map again.
    let past = Memory::small(4 * MIB)?;
    let (result, status) = map(file, id, 14 * MIB, past.address(), 4 * MIB);
    fails(result, EINVAL, "a map past the guest pages")?;
    if status != Status::INVALID_PARAMETER.0 {
        return Err(format!("a map past the guest pages: status {status:#x}"));
    }
    if pool(file)? != mapped {
        return Err(format!("after a failed map: {:?}", pool(file)?));
    }
    let (result, _) = map(file, id, 14 * MIB, past.address(), 2 * MIB);
    result.map_err(|e| format!("MAP_GPA after a failed map: {e}"))?;
    // The teardown unmaps the memory, so hv deletes the partition, and withdraws every frame.
    deleted(file, id)
}

/// Deletes `partition`, and checks that hv has no partition and no pool frame left.
fn deleted(file: &File, partition: u64) -> Outcome {
    delete(file, partition).map_err(|e| format!("DELETE_PARTITION: {e}"))?;
    let stats = stats(file)?;
    if (stats.partitions, stats.pool_frames) != (0, 0) {
        return Err(format!("after the teardown: {stats:?}"));
    }
    Ok(())
}

/// Huge pages map as large pages, which take no table, where the guest range is 2 MiB-aligned
/// too; elsewhere they map 4 KiB at a time. A map that fails after a large rep unmaps it again.
pub(crate) fn large_pages(file: &File) -> Outcome {
    let id = create(file)?;
    let (low, high) = (Memory::huge(4 * MIB)?, Memory::huge(4 * MIB)?);
    let free = DEPOSIT_PAGES - PARTITION_FRAMES;
    // Past the fake hv's 16 MiB of guest pages, the second large page fails after the first
    // mapped: hvdrv unmaps the first again, so its frames map again below.
    let (result, status) = map(file, id, 14 * MIB, low.address(), 4 * MIB);
    fails(result, EINVAL, "large pages past the guest pages")?;
    if status != Status::INVALID_PARAMETER.0 {
        return Err(format!("large pages past the guest pages: {status:#x}"));
    }
    let (result, _) = map(file, id, 4 * MIB, low.address(), 4 * MIB);
    result.map_err(|e| format!("MAP_GPA of huge pages: {e}"))?;
    if pool(file)? != (DEPOSIT_PAGES, free) {
        return Err(format!("large pages took tables: {:?}", pool(file)?));
    }
    // From 4 KiB into a huge page: its first 2 MiB guest chunk maps 4 KiB pages, with a table, and
    // its second maps the next huge page as a large page.
    let (address, size) = (high.address() + PAGE, 4 * MIB - PAGE);
    let (result, _) = map(file, id, 8 * MIB + PAGE, address, size);
    result.map_err(|e| format!("MAP_GPA of a huge page's end: {e}"))?;
    if pool(file)? != (DEPOSIT_PAGES, free - TABLE_FRAMES) {
        return Err(format!("mixed pages: {:?}", pool(file)?));
    }
    // A large page whose first frame is free but whose others are mapped would alias them.
    let (result, status) = map(file, id, 12 * MIB, high.address(), 2 * MIB);
    fails(result, EEXIST, "a large page over mapped frames")?;
    if status != Status::OBJECT_IN_USE.0 {
        return Err(format!("a large page over mapped frames: {status:#x}"));
    }
    // The teardown unmaps the large pages whole, and the 4 KiB ones 4 KiB at a time.
    deleted(file, id)
}

/// `UNMAP_GPA` takes ranges that cover whole mappings, and holes; its memory can map again.
pub(crate) fn unmapping(file: &File) -> Outcome {
    let id = create(file)?;
    let (small, huge) = (Memory::small(2 * MIB)?, Memory::huge(4 * MIB)?);
    let mapped = |file| {
        let (result, _) = map(file, id, PAGE, small.address(), 2 * MIB);
        result.map_err(|e| format!("MAP_GPA of 4 KiB pages: {e}"))?;
        let (result, _) = map(file, id, 4 * MIB, huge.address(), 4 * MIB);
        result.map_err(|e| format!("MAP_GPA of large pages: {e}"))
    };
    mapped(file)?;
    let (result, status) = unmap(file, id, 0, 2 * MIB);
    fails(result, EINVAL, "unmapping part of a mapping")?;
    if status != 0 {
        return Err(format!("unmapping part of a mapping: status {status:#x}"));
    }
    fails(
        unmap(file, id, 6 * MIB, 4 * MIB).0,
        EINVAL,
        "unmapping a large page's end",
    )?;
    // A range that holds the 4 KiB mapping whole but the large one only in part changes nothing:
    // the 4 KiB mapping stays, so its guest pages can't map again.
    fails(
        unmap(file, id, 0, 6 * MIB).0,
        EINVAL,
        "unmapping a mapping and part of another",
    )?;
    let (result, _) = map(file, id, PAGE, small.address(), 2 * MIB);
    fails(result, EEXIST, "4 KiB pages after a refused unmap")?;
    // Both mappings, and the holes around them.
    let (result, _) = unmap(file, id, 0, 16 * MIB);
    result.map_err(|e| format!("UNMAP_GPA: {e}"))?;
    let free = DEPOSIT_PAGES - PARTITION_FRAMES;
    if pool(file)? != (DEPOSIT_PAGES, free) {
        return Err(format!("unmapped: {:?}", pool(file)?));
    }
    // hv unmapped the pages too, so the same guest pages map again; and a range of holes unmaps.
    mapped(file)?;
    let (result, _) = unmap(file, id, 12 * MIB, 4 * MIB);
    result.map_err(|e| format!("UNMAP_GPA of holes: {e}"))?;
    let (result, _) = unmap(file, id, PAGE, 2 * MIB);
    result.map_err(|e| format!("UNMAP_GPA of one mapping: {e}"))?;
    deleted(file, id)
}

/// Malformed arguments, read-only memory with write rights, and another file's partition fail
/// before they change anything; so does a range that hv refuses. Read-only memory maps without
/// write rights.
pub(crate) fn arguments(file: &File) -> Outcome {
    let id = create(file)?;
    let memory = Memory::small(2 * MIB)?;
    let rw = (Access::READ.0 | Access::WRITE.0) as u32;
    let valid = uapi::MapGpa {
        partition: id,
        guest_address: 0,
        user_address: memory.address(),
        size: 2 * MIB,
        access: rw,
        ..Default::default()
    };
    let invalid = [
        (
            "an unaligned guest address",
            uapi::MapGpa {
                guest_address: 1,
                ..valid
            },
        ),
        (
            "an unaligned address",
            uapi::MapGpa {
                user_address: valid.user_address + 1,
                ..valid
            },
        ),
        ("no size", uapi::MapGpa { size: 0, ..valid }),
        (
            "a partial page",
            uapi::MapGpa {
                size: PAGE + 1,
                ..valid
            },
        ),
        (
            "an overflow",
            uapi::MapGpa {
                guest_address: u64::MAX - PAGE + 1,
                ..valid
            },
        ),
        (
            "write-only rights",
            uapi::MapGpa {
                access: Access::WRITE.0 as u32,
                ..valid
            },
        ),
        (
            "a reserved right",
            uapi::MapGpa {
                access: rw | 8,
                ..valid
            },
        ),
        (
            "a reserved field",
            uapi::MapGpa {
                reserved: 1,
                ..valid
            },
        ),
    ];
    for (what, mut arg) in invalid {
        fails(call(file, uapi::MAP_GPA, &mut arg), EINVAL, what)?;
    }
    let read_only = Memory::new(2 * MIB, PROT_READ, 0)?;
    let mut arg = uapi::MapGpa {
        user_address: read_only.address(),
        ..valid
    };
    fails(
        call(file, uapi::MAP_GPA, &mut arg),
        EFAULT,
        "read-only memory",
    )?;
    // Without write rights, hvdrv pins it for reading alone.
    let mut arg = uapi::MapGpa {
        access: (Access::READ.0 | Access::EXECUTE.0) as u32,
        ..arg
    };
    call(file, uapi::MAP_GPA, &mut arg)
        .map_err(|e| format!("MAP_GPA of read-only memory without write rights: {e}"))?;
    let (result, _) = unmap(file, id, 0, 2 * MIB);
    result.map_err(|e| format!("UNMAP_GPA of read-only memory: {e}"))?;
    let other = open().map_err(|e| format!("open: {e}"))?;
    fails(
        call(&other, uapi::MAP_GPA, &mut { valid }),
        ENOENT,
        "another file's map",
    )?;
    fails(
        unmap(&other, id, 0, 2 * MIB).0,
        ENOENT,
        "another file's unmap",
    )?;
    let mut arg = uapi::UnmapGpa {
        partition: id,
        size: 2 * MIB,
        reserved: [0, 1, 0],
        ..Default::default()
    };
    fails(
        call(file, uapi::UNMAP_GPA, &mut arg),
        EINVAL,
        "an unmap's reserved field",
    )?;
    // The fake hv maps 16 MiB of guest pages: past them, MapGpaPages fails at its second rep,
    // after it mapped the first.
    let (result, status) = map(file, id, 16 * MIB - PAGE, memory.address(), 2 * MIB);
    fails(result, EINVAL, "guest pages that hv refuses")?;
    if status != Status::INVALID_PARAMETER.0 {
        return Err(format!("guest pages that hv refuses: status {status:#x}"));
    }
    // Nothing of the range stays mapped or pinned, so the same memory maps elsewhere.
    let (result, _) = map(file, id, 0, memory.address(), 2 * MIB);
    result.map_err(|e| format!("MAP_GPA after a refused one: {e}"))?;
    deleted(file, id)
}

/// A map that fails after it mapped some pages leaves nothing mapped or pinned, so it can be
/// made again.
pub(crate) fn rollback(file: &File) -> Outcome {
    let other = open().map_err(|e| format!("open: {e}"))?;
    let mut partitions = Vec::new();
    // Seven partitions leave the pool full, with one table's frames free.
    for _ in 0..7 {
        partitions.push(create(&other)?);
    }
    let (id, spare) = (partitions[6], partitions[5]);
    let memory = Memory::small(2 * MIB)?;
    // Two tables: the first takes the last free frames, and the deposit for the second fails.
    let (result, status) = map(&other, id, PAGE, memory.address(), 2 * MIB);
    fails(result, ENOMEM, "a map without memory for its tables")?;
    if status != INSUFFICIENT_MEMORY {
        return Err(format!("a map without memory: status {status:#x}"));
    }
    if pool(file)? != (2 * DEPOSIT_PAGES, TABLE_FRAMES) {
        return Err(format!("after the rollback: {:?}", pool(file)?));
    }
    delete(&other, spare).map_err(|e| format!("DELETE_PARTITION: {e}"))?;
    let (result, _) = map(&other, id, PAGE, memory.address(), 2 * MIB);
    result.map_err(|e| format!("MAP_GPA again: {e}"))?;
    drop(other);
    let stats = stats(file)?;
    if (stats.partitions, stats.pool_frames) != (0, 0) {
        return Err(format!("after the teardown: {stats:?}"));
    }
    Ok(())
}
