// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The memory ioctls: `MAP_GPA`.

use std::{
    ffi::{c_int, c_void},
    fs::File,
    io, ptr,
};

use crate::{
    EEXIST, Outcome, call, fails,
    hv_abi::memory::Access,
    hvcall::stats,
    partitions::{create, delete},
    uapi,
};

unsafe extern "C" {
    fn mmap(
        addr: *mut c_void,
        len: usize,
        prot: c_int,
        flags: c_int,
        fd: c_int,
        off: i64,
    ) -> *mut c_void;
    fn munmap(addr: *mut c_void, len: usize) -> c_int;
    fn madvise(addr: *mut c_void, len: usize, advice: c_int) -> c_int;
}

const PROT_READ: c_int = 1;
const PROT_WRITE: c_int = 2;
const MAP_PRIVATE: c_int = 0x02;
const MAP_ANONYMOUS: c_int = 0x20;
const MAP_HUGETLB: c_int = 0x40000;
const MADV_NOHUGEPAGE: c_int = 15;

const MIB: u64 = 1 << 20;
const PAGE: u64 = 4096;
/// The pages that hvdrv deposits at a time, the pool frames that a partition's metadata takes in
/// the fake hv, and those of the table of each 2 MiB guest chunk that holds 4 KiB mappings.
const DEPOSIT_PAGES: u64 = 64;
const PARTITION_FRAMES: u64 = 16;
const TABLE_FRAMES: u64 = 16;

/// Memory of the test's, from `mmap`.
struct Memory {
    address: *mut c_void,
    size: usize,
}

impl Memory {
    /// Writable anonymous memory, with the `mmap` flags `flags` too.
    fn new(size: u64, flags: c_int) -> Result<Self, String> {
        let size = size as usize;
        let (prot, flags) = (PROT_READ | PROT_WRITE, flags | MAP_PRIVATE | MAP_ANONYMOUS);
        // SAFETY: A new anonymous mapping aliases nothing.
        let address = unsafe { mmap(ptr::null_mut(), size, prot, flags, -1, 0) };
        if address.addr() == usize::MAX {
            return Err(format!("mmap: {}", io::Error::last_os_error()));
        }
        Ok(Self { address, size })
    }

    /// Memory of 4 KiB pages: no transparent huge pages.
    fn small(size: u64) -> Result<Self, String> {
        let memory = Self::new(size, 0)?;
        // SAFETY: The range is the mapping's.
        if unsafe { madvise(memory.address, memory.size, MADV_NOHUGEPAGE) } != 0 {
            return Err(format!("madvise: {}", io::Error::last_os_error()));
        }
        Ok(memory)
    }

    /// Memory of 2 MiB huge pages, from the ones that `tests/check.sh` reserves.
    fn huge(size: u64) -> Result<Self, String> {
        Self::new(size, MAP_HUGETLB)
    }

    fn address(&self) -> u64 {
        self.address.addr() as u64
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
        ..Default::default()
    };
    (call(file, uapi::MAP_GPA, &mut arg), arg.status)
}

/// The frames in the fake hv's pool, and how many are free.
fn pool(file: &File) -> Result<(u64, u64), String> {
    let stats = stats(file)?;
    Ok((stats.pool_frames, stats.pool_free))
}

/// Mapping, with deposits from a rep in the middle of a call; overlaps; and teardown with memory
/// mapped. Each mapping starts 4 KiB into a 2 MiB chunk and covers part of the next, so it maps
/// 4 KiB pages, whose tables take the fake hv's pool frames: one table per chunk.
pub(crate) fn lifecycle(file: &File) -> Outcome {
    let id = create(file)?;
    let (low, high) = (Memory::small(2 * MIB)?, Memory::small(2 * MIB)?);
    // The partition's creation deposited 64 pages.
    let free = DEPOSIT_PAGES - PARTITION_FRAMES;
    let (result, _) = map(file, id, PAGE, low.address(), 2 * MIB);
    result.map_err(|e| format!("MAP_GPA: {e}"))?;
    let mapped = (DEPOSIT_PAGES, free - 2 * TABLE_FRAMES);
    if pool(file)? != mapped {
        return Err(format!("mapped: {:?}", pool(file)?));
    }
    let (result, status) = map(file, id, MIB, high.address(), 2 * MIB);
    fails(result, EEXIST, "an overlapping mapping")?;
    if status != 0 {
        return Err(format!("an overlapping mapping: status {status:#x}"));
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
/// too; elsewhere they map 4 KiB at a time.
pub(crate) fn large_pages(file: &File) -> Outcome {
    let id = create(file)?;
    let (low, high) = (Memory::huge(4 * MIB)?, Memory::huge(4 * MIB)?);
    let free = DEPOSIT_PAGES - PARTITION_FRAMES;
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
    // The teardown unmaps the large pages whole, and the 4 KiB ones 4 KiB at a time.
    deleted(file, id)
}
