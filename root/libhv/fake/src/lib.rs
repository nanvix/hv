// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A fake of hvdrv's `/dev/hv`, and of hv behind it, for the tests of libhv and of its users. It
//! implements libhv's [`Device`] in memory, as hvdrv and hv behave (docs/hvdrv.md, docs/abi.md),
//! and the tests set what it reports and which request fails.

use std::io;
use std::ptr::NonNull;
use std::sync::{Arc, Mutex, MutexGuard};

use libhv::hv_abi::hypercall::Status;
use libhv::uapi;
use libhv::{Device, Ioctl, RunPage};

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
        if let Some((kind, failed)) = state.failure.take() {
            if let Some(status) = status(&mut ioctl) {
                *status = failed.0;
            }
            return Err(kind.into());
        }
        match ioctl {
            Ioctl::GetInfo(info) => *info = state.info,
            _ => return Err(io::ErrorKind::Unsupported.into()),
        }
        Ok(())
    }

    fn map_run_page(&self, _: u64) -> io::Result<NonNull<RunPage>> {
        Err(io::ErrorKind::Unsupported.into())
    }

    unsafe fn unmap_run_page(&self, _: NonNull<RunPage>) {}
}
