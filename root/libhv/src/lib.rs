// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A safe Rust API over hvdrv's `/dev/hv` (docs/hvdrv.md), for the root partition's VMMs and
//! tools: OpenVMM's `virt_hv`, `hv-testvmm`, and `hvctl`.
//!
//! - [`Hv`] is an open `/dev/hv`. A VMM opens it once, and the partitions that it creates
//!   through it are its own: hvdrv tears them down when the device closes.
//! - Partitions, VPs, registers, and statuses are hv's, so libhv takes and returns `hv-abi`'s
//!   types, which it re-exports.
//! - A failed request returns an [`Error`] with hvdrv's errno and, when one of its hypercalls
//!   failed, hv's exact status.
//!
//! libhv reaches hvdrv through a [`Device`]: `/dev/hv` itself, which exists only on Linux, or a
//! test's fake. It builds with hv's toolchain and with OpenVMM's, because `virt_hv` links it.

mod device;
mod diag;
mod error;
mod event;
mod exit;
mod hvcall;
mod partition;
mod policy;
mod vp;

use std::sync::Arc;

use hv_abi::discovery::{FastPaths, Features};

pub use device::{Device, Ioctl, RunPage};
pub use diag::LogChunk;
pub use error::{Error, Result, status_name};
pub use event::{Interrupt, Translation, VirtualInterrupt};
pub use exit::Exit;
pub use hv_abi;
pub use hvdrv_uapi as uapi;
pub use partition::{MapFlags, Partition};
pub use vp::{DispatchOutcome, Vp};

/// An open `/dev/hv`: the VMM's handle to hv.
pub struct Hv {
    device: Arc<dyn Device>,
}

impl Hv {
    /// Opens `/dev/hv`, which exists only under hv, with hvdrv loaded, and which only root may
    /// open.
    pub fn open() -> Result<Self> {
        let device = device::open().map_err(|error| Error::io("open /dev/hv", error))?;
        Ok(Self { device })
    }

    /// Takes an open `/dev/hv`, such as one that a more privileged process passed on.
    #[cfg(target_os = "linux")]
    pub fn from_file(file: std::fs::File) -> Self {
        Self::with_device(device::DevHv::from(file))
    }

    /// Uses `device` in place of `/dev/hv`, such as a test's fake.
    pub fn with_device(device: impl Device + 'static) -> Self {
        Self {
            device: Arc::new(device),
        }
    }

    /// What hvdrv and hv's discovery leaves report.
    pub fn info(&self) -> Result<Info> {
        let mut info = uapi::Info::default();
        // SAFETY: GET_INFO's argument names no memory.
        let result = unsafe { self.device.ioctl(Ioctl::GetInfo(&mut info)) };
        result.map_err(|error| Error::io("GET_INFO", error))?;
        // Version 1 of hvdrv's interface reports the rest with GET_INFO_EX; an older hvdrv's is
        // all zeros, as an hv's that doesn't report it (docs/hvdrv.md).
        let mut extended = uapi::InfoEx::default();
        if info.version >= 1 {
            // SAFETY: GET_INFO_EX's argument names no memory.
            let result = unsafe { self.device.ioctl(Ioctl::GetInfoEx(&mut extended)) };
            result.map_err(|error| Error::io("GET_INFO_EX", error))?;
        }
        Ok(Info {
            version: info.version,
            abi_version: info.abi_version,
            features: Features(info.features),
            max_vps: info.max_vps,
            gpa_width: info.gpa_width,
            max_partitions: info.max_partitions,
            tsc_frequency: info.tsc_frequency,
            fast_paths: FastPaths(extended.fast_paths),
        })
    }

    /// Creates a child partition, in setup. When hv already holds as many partitions as it can,
    /// this fails with hv's `NO_RESOURCES` (hvdrv's `ENOSPC`), and the error says that the
    /// partition limit is reached. While any of the root's cores has two threads online, hvdrv
    /// takes the calling thread's core-scheduling cookie for the partition's, and fails with
    /// `EPERM` if the thread has none, or if another partition has it (docs/hvdrv.md, "SMT
    /// siblings"): the partition's VPs then run only on threads with that cookie, which the threads
    /// that this one starts inherit.
    pub fn create_partition(&self) -> Result<Partition> {
        Partition::create(&self.device, 0)
    }

    /// Creates a child partition with `flags`, as [`Self::create_partition`] does. The flags are
    /// hv-abi's `CreatePartitionInput` flags: `FLAG_APIC` creates a stage B partition, whose APICs
    /// are hv's (docs/abi.md, "Stage B"), and needs `Features::APIC` in [`Info::features`]. hvdrv
    /// fails an unknown flag, or one that it or hv doesn't serve, with `EINVAL`.
    pub fn create_partition_with(&self, flags: u64) -> Result<Partition> {
        Partition::create(&self.device, flags)
    }
}

/// What `/dev/hv` reports: the version of hvdrv's interface, and hv's discovery leaves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Info {
    /// The version of hvdrv's interface. Later versions add ioctls, and keep the ones that libhv
    /// uses.
    pub version: u32,
    /// hv's ABI version. Later versions add to v0, whose encodings libhv uses.
    pub abi_version: u32,
    /// What hv offers beyond v0's calls.
    pub features: Features,
    /// The most VPs that a partition can have, above every VP index.
    pub max_vps: u32,
    /// The width of a child's guest-physical addresses, in bits.
    pub gpa_width: u32,
    /// The most partitions that hv holds at once, the root's included, so at most one fewer
    /// children across all VMMs; 0 from an hv that doesn't report it. `create_partition` fails
    /// with the partition limit reached beyond it.
    pub max_partitions: u32,
    /// The TSC's frequency, in Hz, at which a child's TSC counts too.
    pub tsc_frequency: u64,
    /// The Hyper-V enlightenment fast paths that hv has (docs/abi.md, "Enlightenment fast
    /// paths"), which `Partition::set_hypercall_policy` takes: none from an hv without them, as in
    /// v0, or through an hvdrv of version 0.
    pub fast_paths: FastPaths,
}
