// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP ioctls, `CREATE_VP` and `DELETE_VP`, and the run pages that the VMM maps.

use std::{
    ffi::{c_int, c_void},
    fs::File,
    io,
    mem::offset_of,
    os::fd::AsRawFd,
    ptr,
};

use crate::{
    EBUSY, EEXIST, EFAULT, EINVAL, ENOENT, EPERM, INVALID_PARTITION_STATE, Outcome, call, fails,
    hv_abi::run_page::RegisterPage,
    hvcall::stats,
    memory::{MAP_PRIVATE, PROT_READ, PROT_WRITE, call_read_only, mmap, munmap},
    open,
    partitions::{create, delete, finalize},
    uapi,
};

unsafe extern "C" {
    fn mprotect(addr: *mut c_void, len: usize, prot: c_int) -> c_int;
}

const PROT_EXEC: c_int = 4;
const MAP_SHARED: c_int = 0x01;
const EACCES: i32 = 13;

/// hv's `INVALID_VP_INDEX` and `OBJECT_IN_USE` statuses.
const INVALID_VP_INDEX: u16 = 0x000e;
const OBJECT_IN_USE: u16 = 0x0019;
/// The most VPs that a partition has in the fake hv.
const FAKE_MAX_VPS: u32 = 8;

/// A VP's run page, mapped from the file that created the VP.
pub(crate) struct RunPage(*mut c_void);

// SAFETY: The mapping is the process's, and the test's threads access it with volatile accesses.
unsafe impl Sync for RunPage {}

impl RunPage {
    /// Maps `size` bytes at `offset` of `file`, with `prot` and the `mmap` flags `flags`.
    fn map(file: &File, offset: u64, size: usize, prot: c_int, flags: c_int) -> io::Result<Self> {
        let fd = file.as_raw_fd();
        // SAFETY: A new mapping of the file aliases nothing of the test's.
        let address = unsafe { mmap(ptr::null_mut(), size, prot, flags, fd, offset as i64) };
        if address.addr() == usize::MAX {
            return Err(io::Error::last_os_error());
        }
        Ok(Self(address))
    }

    /// The run page's field at byte `offset`: in the control page, then the register page.
    pub(crate) fn read<T: Copy>(&self, offset: usize) -> T {
        // SAFETY: The run page is mapped, and holds a `T` at `offset`.
        unsafe { self.0.add(offset).cast::<T>().read_volatile() }
    }

    /// Writes the run page's field at byte `offset`, as a VMM does.
    pub(crate) fn write<T: Copy>(&self, offset: usize, value: T) {
        // SAFETY: The run page is mapped, and holds a `T` at `offset`.
        unsafe { self.0.add(offset).cast::<T>().write_volatile(value) }
    }

    /// The register page's field at `offset`.
    fn register<T: Copy>(&self, offset: usize) -> T {
        self.read(uapi::PAGE_SIZE + offset)
    }
}

impl Drop for RunPage {
    fn drop(&mut self) {
        // SAFETY: The test doesn't use the mapping anymore.
        unsafe { munmap(self.0, uapi::RUN_PAGE_SIZE) };
    }
}

/// Creates VP `vp`; returns the result, the run page's offset, and the failed call's status.
pub(crate) fn create_vp(file: &File, partition: u64, vp: u32) -> (io::Result<()>, u64, u16) {
    let mut arg = uapi::CreateVp {
        partition,
        vp,
        ..Default::default()
    };
    let result = call(file, uapi::CREATE_VP, &mut arg);
    (result, arg.run_page_offset, arg.status)
}

pub(crate) fn delete_vp(file: &File, partition: u64, vp: u32) -> io::Result<()> {
    let mut arg = uapi::Vp {
        partition,
        vp,
        ..Default::default()
    };
    call(file, uapi::DELETE_VP, &mut arg)
}

/// Maps the run page at `offset` as a VMM does.
pub(crate) fn run_page(file: &File, offset: u64) -> Result<RunPage, String> {
    let (prot, flags) = (PROT_READ | PROT_WRITE, MAP_SHARED);
    RunPage::map(file, offset, uapi::RUN_PAGE_SIZE, prot, flags).map_err(|e| format!("mmap: {e}"))
}

/// Checks that `failed` holds the hypercall's failure with `errno` and `status`.
fn refused(failed: (io::Result<()>, u64, u16), errno: i32, status: u16, what: &str) -> Outcome {
    fails(failed.0, errno, what)?;
    if failed.2 != status {
        return Err(format!("{what}: status {:#x}", failed.2));
    }
    Ok(())
}

/// Creating and deleting VPs, their run pages, and a VP whose run page's offset can't reach its
/// caller; and the teardown of a partition with VPs.
pub(crate) fn lifecycle(file: &File) -> Outcome {
    let id = create(file)?;
    let (result, offset, _) = create_vp(file, id, 0);
    result.map_err(|e| format!("CREATE_VP: {e}"))?;
    let page = run_page(file, offset)?;
    // hv registered the pages that the file maps: their register page holds the reset state.
    let version: u16 = page.register(offset_of!(RegisterPage, version));
    let rip: u64 = page.register(offset_of!(RegisterPage, rip));
    if (version, rip) != (1, 0xfff0) {
        return Err(format!(
            "the register page: version {version}, RIP {rip:#x}"
        ));
    }
    refused(create_vp(file, id, 0), EEXIST, OBJECT_IN_USE, "a VP twice")?;
    let beyond = create_vp(file, id, FAKE_MAX_VPS);
    refused(beyond, EINVAL, INVALID_VP_INDEX, "a VP beyond the limit")?;
    let (result, other, _) = create_vp(file, id, 1);
    result.map_err(|e| format!("CREATE_VP of VP 1: {e}"))?;
    if other == offset {
        return Err(format!("two VPs' run pages at {offset:#x}"));
    }
    // A VP whose run page's offset can't reach the caller goes again: here the offset is in the
    // argument's read-only first 16 bytes, so its write-back fails after `CreateVp`.
    let arg = uapi::CreateVp {
        partition: id,
        vp: 3,
        ..Default::default()
    };
    let read_only = offset_of!(uapi::CreateVp, vp);
    let (result, _) = call_read_only(file, uapi::CREATE_VP, arg, read_only)?;
    fails(result, EFAULT, "CREATE_VP with a read-only offset")?;
    let (result, _, _) = create_vp(file, id, 3);
    result.map_err(|e| format!("CREATE_VP after a rolled-back one: {e}"))?;
    delete_vp(file, id, 0).map_err(|e| format!("DELETE_VP: {e}"))?;
    // The mapping keeps the run page after the VP goes.
    if page.register::<u64>(offset_of!(RegisterPage, rip)) != 0xfff0 {
        return Err("the run page changed after DELETE_VP".into());
    }
    fails(delete_vp(file, id, 0), ENOENT, "a deleted VP")?;
    finalize(file, id)
        .0
        .map_err(|e| format!("FINALIZE_PARTITION: {e}"))?;
    let late = create_vp(file, id, 2);
    refused(
        late,
        EBUSY,
        INVALID_PARTITION_STATE,
        "a VP after finalizing",
    )?;
    // The teardown deletes VPs 1 and 3, so hv deletes the partition.
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))?;
    let stats = stats(file)?;
    if (stats.partitions, stats.pool_frames) != (0, 0) {
        return Err(format!("after the teardown: {stats:?}"));
    }
    Ok(())
}

/// A run page maps only shared, whole, never executable, and from the file that created its VP.
pub(crate) fn mappings(file: &File) -> Outcome {
    let id = create(file)?;
    let (result, offset, _) = create_vp(file, id, 0);
    result.map_err(|e| format!("CREATE_VP: {e}"))?;
    let rw = PROT_READ | PROT_WRITE;
    let size = uapi::RUN_PAGE_SIZE;
    let invalid = [
        ("a private mapping", offset, size, rw, MAP_PRIVATE),
        ("half a run page", offset, size / 2, rw, MAP_SHARED),
        (
            "an offset of no VP",
            offset + 64 * size as u64,
            size,
            rw,
            MAP_SHARED,
        ),
    ];
    for (what, offset, size, prot, flags) in invalid {
        let result = RunPage::map(file, offset, size, prot, flags).map(drop);
        fails(result, EINVAL, what)?;
    }
    // An executable mapping fails: hvdrv refuses it, unless /dev's noexec mount refuses it first.
    let exec = RunPage::map(file, offset, size, rw | PROT_EXEC, MAP_SHARED).map(drop);
    match exec {
        Err(error) if matches!(error.raw_os_error(), Some(EINVAL | EPERM)) => {}
        other => return Err(format!("an executable mapping: {other:?}")),
    }
    let page = run_page(file, offset)?;
    // SAFETY: The range is the mapping's.
    let result = match unsafe { mprotect(page.0, size, PROT_READ | PROT_EXEC) } {
        0 => Ok(()),
        _ => Err(io::Error::last_os_error()),
    };
    fails(result, EACCES, "making a run page executable")?;
    let other = open().map_err(|e| format!("open: {e}"))?;
    let result = RunPage::map(&other, offset, size, rw, MAP_SHARED).map(drop);
    fails(result, EINVAL, "another file's run page")?;
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))
}

/// A mapped run page keeps its file open, so the file's partitions go only once it's unmapped.
pub(crate) fn file_lifetime(file: &File) -> Outcome {
    let other = open().map_err(|e| format!("open: {e}"))?;
    let id = create(&other)?;
    let (result, offset, _) = create_vp(&other, id, 0);
    result.map_err(|e| format!("CREATE_VP: {e}"))?;
    let page = run_page(&other, offset)?;
    drop(other);
    if stats(file)?.partitions != 1 {
        return Err("the partition went with the file's descriptor".into());
    }
    drop(page);
    let stats = stats(file)?;
    if (stats.partitions, stats.pool_frames) != (0, 0) {
        return Err(format!("after the run page's unmap: {stats:?}"));
    }
    Ok(())
}
