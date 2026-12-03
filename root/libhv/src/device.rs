// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The device behind libhv: `/dev/hv`'s ioctls and run-page mappings (docs/hvdrv.md, "The
//! /dev/hv interface"), or a test's fake of them.

#[cfg(target_os = "linux")]
mod linux;

use std::io;
use std::ptr::NonNull;
use std::sync::Arc;

use hv_abi::run_page::{ControlPage, RegisterPage};
use hvdrv_uapi as uapi;

#[cfg(target_os = "linux")]
pub(crate) use linux::DevHv;

/// hvdrv's interface: its ioctls, and the mappings of the VPs' run pages.
pub trait Device: Send + Sync {
    /// Issues an ioctl, which returns its errno, and writes the status of a failed hypercall to
    /// its argument's `status`.
    ///
    /// # Safety
    /// The memory that the argument names is valid for what the ioctl does with it: hvdrv reads
    /// and writes buffers, and maps memory to a guest until it's unmapped. No Rust reference
    /// covers the run page of a VP whose state the ioctl changes, but atomics', because hv writes
    /// it.
    unsafe fn ioctl(&self, ioctl: Ioctl<'_>) -> io::Result<()>;

    /// Maps the run page at `offset`, which `CREATE_VP` returned: shared, readable, and
    /// writable.
    fn map_run_page(&self, offset: u64) -> io::Result<NonNull<RunPage>>;

    /// Unmaps a run page.
    ///
    /// # Safety
    /// `page` is a mapping that [`Device::map_run_page`] returned, which nothing uses anymore.
    unsafe fn unmap_run_page(&self, page: NonNull<RunPage>);
}

/// An ioctl of `/dev/hv`, with its argument.
#[derive(Debug)]
pub enum Ioctl<'a> {
    GetInfo(&'a mut uapi::Info),
    CreatePartition(&'a mut uapi::CreatePartition),
    DeletePartition(&'a mut u64),
    FinalizePartition(&'a mut uapi::Partition),
    MapGpa(&'a mut uapi::MapGpa),
    UnmapGpa(&'a mut uapi::UnmapGpa),
    CreateVp(&'a mut uapi::CreateVp),
    DeleteVp(&'a mut uapi::Vp),
    RunVp(&'a mut uapi::Vp),
    GetVpState(&'a mut uapi::VpState),
    SetVpState(&'a mut uapi::VpState),
    Hvcall(&'a mut uapi::Hvcall),
}

/// A VP's run page, as it's mapped (docs/abi.md, "The run page").
#[repr(C)]
pub struct RunPage {
    pub control: ControlPage,
    pub registers: RegisterPage,
}

const _: () = assert!(size_of::<RunPage>() == uapi::RUN_PAGE_SIZE);

/// Opens `/dev/hv`.
#[cfg(target_os = "linux")]
pub(crate) fn open() -> io::Result<Arc<dyn Device>> {
    Ok(Arc::new(DevHv::open()?))
}

/// Outside Linux, there's no `/dev/hv`.
#[cfg(not(target_os = "linux"))]
pub(crate) fn open() -> io::Result<Arc<dyn Device>> {
    Err(io::ErrorKind::Unsupported.into())
}
