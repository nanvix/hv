// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! `/dev/hv` itself.

use std::ffi::c_void;
use std::fs::File;
use std::io;
use std::os::fd::AsRawFd;
use std::ptr::{self, NonNull};

use hvdrv_uapi as uapi;

use super::{Device, Ioctl, RunPage};

/// An open `/dev/hv`.
pub struct DevHv(File);

impl DevHv {
    pub fn open() -> io::Result<Self> {
        let file = File::options().read(true).write(true).open(uapi::DEVICE)?;
        Ok(Self(file))
    }
}

impl From<File> for DevHv {
    fn from(file: File) -> Self {
        Self(file)
    }
}

/// The request number of `ioctl`, and its argument.
fn request(ioctl: Ioctl<'_>) -> (u32, *mut c_void) {
    fn arg<T>(arg: &mut T) -> *mut c_void {
        ptr::from_mut(arg).cast()
    }
    match ioctl {
        Ioctl::GetInfo(info) => (uapi::GET_INFO, arg(info)),
        Ioctl::GetInfoEx(info) => (uapi::GET_INFO_EX, arg(info)),
        Ioctl::CreatePartition(create) => (uapi::CREATE_PARTITION, arg(create)),
        Ioctl::DeletePartition(partition) => (uapi::DELETE_PARTITION, arg(partition)),
        Ioctl::FinalizePartition(partition) => (uapi::FINALIZE_PARTITION, arg(partition)),
        Ioctl::MapGpa(map) => (uapi::MAP_GPA, arg(map)),
        Ioctl::UnmapGpa(unmap) => (uapi::UNMAP_GPA, arg(unmap)),
        Ioctl::CreateVp(create) => (uapi::CREATE_VP, arg(create)),
        Ioctl::DeleteVp(vp) => (uapi::DELETE_VP, arg(vp)),
        Ioctl::RunVp(vp) => (uapi::RUN_VP, arg(vp)),
        Ioctl::GetVpState(state) => (uapi::GET_VP_STATE, arg(state)),
        Ioctl::SetVpState(state) => (uapi::SET_VP_STATE, arg(state)),
        Ioctl::Hvcall(call) => (uapi::HVCALL, arg(call)),
    }
}

// SAFETY: hvdrv maps each VP's run page, its own two pages, shared, at the VP's own offset
// (docs/hvdrv.md), and they hold plain data. hv writes them only while the VP runs and during the
// calls that change its state, hvdrv reads `immediate_exit` atomically, and hvdrv's ioctls access
// only the memory that their arguments name.
unsafe impl Device for DevHv {
    unsafe fn ioctl(&self, ioctl: Ioctl<'_>) -> io::Result<()> {
        let (request, arg) = request(ioctl);
        // SAFETY: `arg` is `request`'s argument, and the caller vouches for the memory that it
        // names.
        let result = unsafe { libc::ioctl(self.0.as_raw_fd(), request as libc::Ioctl, arg) };
        if result < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(())
    }

    fn map_run_page(&self, offset: u64) -> io::Result<NonNull<RunPage>> {
        let offset = libc::off_t::try_from(offset).map_err(|_| io::ErrorKind::InvalidInput)?;
        let (fd, size) = (self.0.as_raw_fd(), uapi::RUN_PAGE_SIZE);
        let (protection, flags) = (libc::PROT_READ | libc::PROT_WRITE, libc::MAP_SHARED);
        // SAFETY: A new mapping, which the kernel places where it overlaps nothing.
        let page = unsafe { libc::mmap(ptr::null_mut(), size, protection, flags, fd, offset) };
        if page == libc::MAP_FAILED {
            return Err(io::Error::last_os_error());
        }
        NonNull::new(page.cast()).ok_or_else(|| io::ErrorKind::AddrNotAvailable.into())
    }

    unsafe fn unmap_run_page(&self, page: NonNull<RunPage>) {
        // SAFETY: The caller passes a mapping of `map_run_page`'s, which nothing uses.
        unsafe { libc::munmap(page.as_ptr().cast(), uapi::RUN_PAGE_SIZE) };
    }
}
