// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VPs: their run pages, and dispatching them.

use std::io;
use std::ptr::NonNull;
use std::sync::Arc;
use std::sync::atomic::AtomicU8;

use hv_abi::partition::PartitionId;
use hv_abi::vp::VpIndex;
use hvdrv_uapi as uapi;

use crate::exit::Exit;
use crate::{Device, Error, Ioctl, Result, RunPage};

/// One of a partition's VPs, with its run page, which hv, hvdrv, and the VMM share (docs/abi.md,
/// "The run page"). Dropping it deletes the VP.
///
/// hv writes the run page while the VP runs, and when a call changes the VP's state, which
/// `&self` methods do; so only `&mut self` methods reference the run page, apart from
/// [`Vp::immediate_exit`].
pub struct Vp {
    device: Arc<dyn Device>,
    partition: PartitionId,
    index: VpIndex,
    run_page: NonNull<RunPage>,
}

// SAFETY: The run page is the VP's own mapping, which any thread may use as the VP's methods do.
unsafe impl Send for Vp {}
// SAFETY: `&self` methods reference the run page only through `immediate_exit`'s atomic, so hv may
// write it while threads share the VP.
unsafe impl Sync for Vp {}

/// How a dispatch ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DispatchOutcome {
    /// The VP exited to the VMM, and the run page holds the exit's message: [`Vp::exit`].
    Exit,
    /// `immediate_exit` or a signal ended the dispatch, before or while the VP ran.
    Cancelled,
}

impl Vp {
    pub(crate) fn create(
        device: &Arc<dyn Device>,
        partition: PartitionId,
        index: u32,
    ) -> Result<Self> {
        let mut arg = uapi::CreateVp {
            partition: partition.0,
            vp: index,
            ..Default::default()
        };
        // SAFETY: CREATE_VP's argument names no memory.
        let result = unsafe { device.ioctl(Ioctl::CreateVp(&mut arg)) };
        Error::check("CREATE_VP", result, arg.status)?;
        let vp = |run_page| Self {
            device: device.clone(),
            partition,
            index: VpIndex(index),
            run_page,
        };
        match device.map_run_page(arg.run_page_offset) {
            Ok(run_page) => Ok(vp(run_page)),
            Err(error) => {
                delete(&**device, partition, VpIndex(index));
                Err(Error::io("mmap of the run page", error))
            }
        }
    }

    pub fn index(&self) -> VpIndex {
        self.index
    }

    /// The run page's `immediate_exit`. While it's nonzero, a dispatch returns
    /// [`DispatchOutcome::Cancelled`] without running the VP. Any thread or signal handler may set
    /// it at any time; hvdrv never clears it, so the VMM clears it before it dispatches again.
    pub fn immediate_exit(&self) -> &AtomicU8 {
        // SAFETY: The device keeps the run page mapped while the VP lives, and while the VP is
        // shared, only atomics access `immediate_exit` (the device's too, as `Device` requires),
        // a byte, which is `AtomicU8`'s layout.
        unsafe { AtomicU8::from_ptr(&raw mut (*self.run_page.as_ptr()).control.immediate_exit) }
    }

    /// The run page. When a dispatch ends with an exit, it holds the exit's message and the VP's
    /// registers; the VMM completes the exit there, and requests injections and windows.
    pub fn run_page(&mut self) -> &mut RunPage {
        // SAFETY: The device keeps the run page mapped while the VP lives, and writes it only
        // during the VP's ioctls (`Device`), which the `&self` methods make: `&mut self` excludes
        // them.
        unsafe { self.run_page.as_mut() }
    }

    /// The message of the exit that ended the last dispatch, by type.
    pub fn exit(&mut self) -> Exit<'_> {
        Exit::decode(&self.run_page().control.message)
    }

    /// Runs the VP on the calling thread until it exits to the VMM, or until `immediate_exit` or
    /// a signal cancels the run (docs/hvdrv.md, "VPs and the run loop").
    pub fn dispatch(&self) -> Result<DispatchOutcome> {
        let mut arg = self.arg();
        // SAFETY: Only `immediate_exit`'s atomic references the run page while the VP is shared.
        match unsafe { self.device.ioctl(Ioctl::RunVp(&mut arg)) } {
            Err(error) if error.kind() == io::ErrorKind::Interrupted => {
                Ok(DispatchOutcome::Cancelled)
            }
            result => Error::check("RUN_VP", result, arg.status).map(|()| DispatchOutcome::Exit),
        }
    }

    fn arg(&self) -> uapi::Vp {
        uapi::Vp {
            partition: self.partition.0,
            vp: self.index.0,
            ..Default::default()
        }
    }
}

impl Drop for Vp {
    fn drop(&mut self) {
        delete(&*self.device, self.partition, self.index);
        // SAFETY: The run page is the VP's mapping, which nothing references once the VP goes.
        unsafe { self.device.unmap_run_page(self.run_page) };
    }
}

/// Deletes a VP, which fails only if hvdrv tore its partition down already.
fn delete(device: &dyn Device, partition: PartitionId, index: VpIndex) {
    let mut arg = uapi::Vp {
        partition: partition.0,
        vp: index.0,
        ..Default::default()
    };
    // SAFETY: DELETE_VP's argument names no memory.
    let _ = unsafe { device.ioctl(Ioctl::DeleteVp(&mut arg)) };
}
