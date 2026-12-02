// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Partitions and their memory, as hvdrv and hv keep them.

use std::io;

use libhv::hv_abi::hypercall::Status;
use libhv::hv_abi::memory::Access;
use libhv::uapi;

use crate::fail;

#[derive(Default)]
pub(crate) struct Partition {
    pub(crate) finalized: bool,
    pub(crate) mappings: Vec<Mapping>,
}

/// A guest-physical range that maps the caller's memory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mapping {
    pub gpa: u64,
    pub size: u64,
    pub user_address: u64,
    /// hv-abi's access rights.
    pub access: u32,
}

impl Mapping {
    fn overlaps(&self, gpa: u64, end: u64) -> bool {
        self.gpa < end && gpa < self.gpa + self.size
    }
}

/// The end of the page-aligned range at `address`, if it's valid.
fn range_end(address: u64, size: u64) -> io::Result<u64> {
    let page = uapi::PAGE_SIZE as u64;
    let end = address.checked_add(size).filter(|_| size != 0);
    end.filter(|_| address.is_multiple_of(page) && size.is_multiple_of(page))
        .ok_or(io::ErrorKind::InvalidInput.into())
}

impl Partition {
    pub(crate) fn finalize(&mut self, arg: &mut uapi::Partition) -> io::Result<()> {
        if self.finalized {
            let busy = io::ErrorKind::ResourceBusy;
            return fail(&mut arg.status, busy, Status::INVALID_PARTITION_STATE);
        }
        self.finalized = true;
        Ok(())
    }

    /// `MAP_GPA`: hvdrv's checks, then hv's. The guest range must be free and within the child's
    /// `gpa_width`, and the caller's memory mustn't already be `mapped`: hv maps a root frame into
    /// one child at most once.
    pub(crate) fn map(
        &mut self,
        arg: &mut uapi::MapGpa,
        gpa_width: u32,
        mapped: bool,
    ) -> io::Result<()> {
        let end = range_end(arg.guest_address, arg.size)?;
        range_end(arg.user_address, arg.size)?;
        if !Access(arg.access.into()).is_valid() {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        if self
            .mappings
            .iter()
            .any(|m| m.overlaps(arg.guest_address, end))
        {
            return Err(io::ErrorKind::AlreadyExists.into());
        }
        if end > 1u64.checked_shl(gpa_width).unwrap_or(u64::MAX) {
            let invalid = io::ErrorKind::InvalidInput;
            return fail(&mut arg.status, invalid, Status::INVALID_PARAMETER);
        }
        if mapped {
            let exists = io::ErrorKind::AlreadyExists;
            return fail(&mut arg.status, exists, Status::OBJECT_IN_USE);
        }
        self.mappings.push(Mapping {
            gpa: arg.guest_address,
            size: arg.size,
            user_address: arg.user_address,
            access: arg.access,
        });
        Ok(())
    }

    /// Unmaps the mappings inside the range, unless one sticks out of it.
    pub(crate) fn unmap(&mut self, arg: &uapi::UnmapGpa) -> io::Result<()> {
        let (gpa, end) = (arg.guest_address, range_end(arg.guest_address, arg.size)?);
        let inside = |m: &Mapping| gpa <= m.gpa && m.gpa + m.size <= end;
        let mut overlapping = self.mappings.iter().filter(|m| m.overlaps(gpa, end));
        if !overlapping.all(inside) {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        self.mappings.retain(|m| !inside(m));
        Ok(())
    }
}
