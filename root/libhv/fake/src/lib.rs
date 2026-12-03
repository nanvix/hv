// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A fake of hvdrv's `/dev/hv`, and of hv behind it, for the tests of libhv and of its users. It
//! implements libhv's [`Device`] in memory, as hvdrv and hv behave (docs/hvdrv.md, docs/abi.md),
//! and the tests set what it reports and which request fails.

mod partition;

use std::collections::BTreeMap;
use std::io;
use std::ptr::NonNull;
use std::sync::{Arc, Mutex, MutexGuard};

use libhv::hv_abi::hypercall::Status;
use libhv::uapi;
use libhv::{Device, Ioctl, RunPage};

pub use partition::Mapping;

/// The fake device. Its clones share their state, so a test keeps one to look into what libhv
/// did with another.
#[derive(Clone)]
pub struct FakeHv {
    state: Arc<Mutex<State>>,
}

struct State {
    info: uapi::Info,
    /// How the next request fails, if the test asked for that.
    failure: Option<(io::ErrorKind, Status)>,
    partitions: BTreeMap<u64, partition::Partition>,
    next_partition: u64,
}

impl FakeHv {
    /// A device that reports hv-abi v0, 256 VPs a partition, 48-bit guest addresses, and a TSC at
    /// 1 GHz.
    pub fn new() -> Self {
        let info = uapi::Info {
            max_vps: 256,
            gpa_width: 48,
            tsc_frequency: 1_000_000_000,
            ..Default::default()
        };
        let state = State {
            info,
            failure: None,
            partitions: BTreeMap::new(),
            next_partition: 1,
        };
        Self {
            state: Arc::new(Mutex::new(state)),
        }
    }

    pub fn set_info(&self, info: uapi::Info) {
        self.state().info = info;
    }

    /// Makes the next request fail with `kind`, and with hv's `status` unless it's `SUCCESS`.
    pub fn fail_next(&self, kind: io::ErrorKind, status: Status) {
        self.state().failure = Some((kind, status));
    }

    /// The device's partitions.
    pub fn partitions(&self) -> Vec<u64> {
        self.state().partitions.keys().copied().collect()
    }

    pub fn is_finalized(&self, partition: u64) -> bool {
        self.state().partitions[&partition].finalized
    }

    /// The partition's memory, by guest-physical address.
    pub fn mappings(&self, partition: u64) -> Vec<Mapping> {
        self.state().partitions[&partition].mappings.clone()
    }

    fn state(&self) -> MutexGuard<'_, State> {
        let poisoned = "a test panicked with the fake's state locked";
        self.state.lock().expect(poisoned)
    }
}

impl Default for FakeHv {
    fn default() -> Self {
        Self::new()
    }
}

impl State {
    /// The partition, if it's the device's.
    fn partition(&mut self, partition: u64) -> io::Result<&mut partition::Partition> {
        let missing = io::ErrorKind::NotFound;
        self.partitions.get_mut(&partition).ok_or(missing.into())
    }

    fn map_gpa(&mut self, arg: &mut uapi::MapGpa) -> io::Result<()> {
        // Overlapping memory stands for frames that another mapping, of any partition, holds.
        let (address, end) = (arg.user_address, arg.user_address.saturating_add(arg.size));
        let mapped = (self.partitions.values())
            .flat_map(|partition| &partition.mappings)
            .any(|m| m.user_address < end && address < m.user_address + m.size);
        let gpa_width = self.info.gpa_width;
        self.partition(arg.partition)?.map(arg, gpa_width, mapped)
    }
}

/// Fails a request with hv's `status`, and with hvdrv's `kind`.
fn fail(arg_status: &mut u16, kind: io::ErrorKind, status: Status) -> io::Result<()> {
    *arg_status = status.0;
    Err(kind.into())
}

/// The `status` field of `ioctl`'s argument, if it has one.
fn status<'a>(ioctl: &'a mut Ioctl<'_>) -> Option<&'a mut u16> {
    match ioctl {
        Ioctl::GetInfo(_) | Ioctl::DeletePartition(_) => None,
        Ioctl::CreatePartition(arg) => Some(&mut arg.status),
        Ioctl::FinalizePartition(arg) => Some(&mut arg.status),
        Ioctl::MapGpa(arg) => Some(&mut arg.status),
        Ioctl::UnmapGpa(arg) => Some(&mut arg.status),
        Ioctl::CreateVp(arg) => Some(&mut arg.status),
        Ioctl::DeleteVp(arg) | Ioctl::RunVp(arg) => Some(&mut arg.status),
        Ioctl::GetVpState(arg) | Ioctl::SetVpState(arg) => Some(&mut arg.status),
        Ioctl::Hvcall(arg) => Some(&mut arg.status),
    }
}

impl Device for FakeHv {
    unsafe fn ioctl(&self, mut ioctl: Ioctl<'_>) -> io::Result<()> {
        let mut state = self.state();
        let failure = state.failure.take();
        // hvdrv writes the status of the hypercall that failed, and zero otherwise.
        if let Some(status) = status(&mut ioctl) {
            *status = failure.map_or(0, |(_, failed)| failed.0);
        }
        if let Some((kind, _)) = failure {
            return Err(kind.into());
        }
        match ioctl {
            Ioctl::GetInfo(info) => *info = state.info,
            Ioctl::CreatePartition(arg) => {
                arg.partition = state.next_partition;
                state.next_partition += 1;
                (state.partitions).insert(arg.partition, partition::Partition::default());
            }
            Ioctl::DeletePartition(partition) => {
                state.partition(*partition)?;
                state.partitions.remove(partition);
            }
            Ioctl::FinalizePartition(arg) => state.partition(arg.partition)?.finalize(arg)?,
            Ioctl::MapGpa(arg) => state.map_gpa(arg)?,
            Ioctl::UnmapGpa(arg) => state.partition(arg.partition)?.unmap(arg)?,
            _ => return Err(io::ErrorKind::Unsupported.into()),
        }
        Ok(())
    }

    fn map_run_page(&self, _: u64) -> io::Result<NonNull<RunPage>> {
        Err(io::ErrorKind::Unsupported.into())
    }

    unsafe fn unmap_run_page(&self, _: NonNull<RunPage>) {}
}
