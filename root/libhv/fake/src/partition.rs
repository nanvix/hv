// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Partitions and their memory and VPs, as hvdrv and hv keep them.

use std::collections::BTreeMap;
use std::io;

use libhv::hv_abi::event::InterruptControl;
use libhv::hv_abi::hypercall::Status;
use libhv::hv_abi::memory::Access;
use libhv::hv_abi::policy::{
    FAST_PATHS, HANDLEABLE_MSRS, MSR_GUEST_OS_ID, MSR_HYPERCALL, MsrRange, TlfsCallCode,
};
use libhv::hv_abi::vp::WakeSet;
use libhv::uapi;

use crate::fail;
use crate::vp::{RunPagePtr, Vp};

pub(crate) struct Partition {
    pub(crate) finalized: bool,
    /// Stage B: hv keeps the VPs' APICs (`CreatePartitionInput::FLAG_APIC`).
    pub(crate) apic: bool,
    pub(crate) tsc_offset: u64,
    /// Stage B: the frequency at which the VPs' APIC timers count in their one-shot and periodic
    /// modes.
    pub(crate) apic_frequency: u64,
    pub(crate) msr_policy: Vec<MsrRange>,
    /// The TLFS hypercalls that hv handles for the child: none when it's created.
    pub(crate) hypercall_policy: Vec<TlfsCallCode>,
    pub(crate) mappings: Vec<Mapping>,
    /// The ranges that `UNMAP_GPA` unmapped, in order: guest-physical address and size.
    pub(crate) unmaps: Vec<(u64, u64)>,
    pub(crate) vps: BTreeMap<u32, Vp>,
    /// Stage B: the interrupts that `ASSERT_VIRTUAL_INTERRUPT` took, in order.
    pub(crate) virtual_interrupts: Vec<VirtualInterruptCall>,
    /// Simulated destination match and its wake set. A named VP need not wake.
    pub(crate) wake: Option<WakeSet>,
    pub(crate) empty_destinations: u64,
}

/// A destination-based interrupt that the fake took: `ASSERT_VIRTUAL_INTERRUPT`'s input, after
/// the partition, as hv-abi encodes it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VirtualInterruptCall {
    pub control: InterruptControl,
    pub destination: u64,
    pub vector: u32,
}

impl Default for Partition {
    /// A new child, in stage A, whose MSR policy holds every MSR that hv can handle but the fast
    /// paths' MSRs, v0's.
    fn default() -> Self {
        let msr = |msr| MsrRange {
            first: msr,
            last: msr,
        };
        let plain = HANDLEABLE_MSRS
            .into_iter()
            .filter(|&msr| !fast_path_msr(msr));
        Self {
            finalized: false,
            apic: false,
            tsc_offset: 0,
            apic_frequency: 0,
            msr_policy: plain.map(msr).collect(),
            hypercall_policy: Vec::new(),
            mappings: Vec::new(),
            unmaps: Vec::new(),
            vps: BTreeMap::new(),
            virtual_interrupts: Vec::new(),
            wake: None,
            empty_destinations: 0,
        }
    }
}

/// Whether `msr` is one of a fast path's MSRs, which a new child's policy doesn't hold: the
/// synthetic MSRs, and fast path 5's MTRRs.
pub(crate) fn fast_path_msr(msr: u32) -> bool {
    FAST_PATHS.iter().any(|path| path.msrs.contains(&msr))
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
        // A hypercall policy needs the hypercall page's MSRs in the MSR policy.
        let holds =
            |msr| (self.msr_policy.iter()).any(|range| (range.first..=range.last).contains(&msr));
        let page = holds(MSR_GUEST_OS_ID) && holds(MSR_HYPERCALL);
        if !self.hypercall_policy.is_empty() && !page {
            let invalid = io::ErrorKind::InvalidInput;
            return fail(&mut arg.status, invalid, Status::INVALID_PARAMETER);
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
        self.unmaps.push((gpa, arg.size));
        Ok(())
    }

    /// The VP, if the partition has it.
    pub(crate) fn vp(&mut self, vp: u32) -> io::Result<&mut Vp> {
        self.vps.get_mut(&vp).ok_or(io::ErrorKind::NotFound.into())
    }

    pub(crate) fn create_vp(
        &mut self,
        arg: &mut uapi::CreateVp,
        max_vps: u32,
        run_page: RunPagePtr,
    ) -> io::Result<()> {
        let status = &mut arg.status;
        if self.finalized {
            let busy = io::ErrorKind::ResourceBusy;
            return fail(status, busy, Status::INVALID_PARTITION_STATE);
        }
        if arg.vp >= max_vps {
            let invalid = io::ErrorKind::InvalidInput;
            return fail(status, invalid, Status::INVALID_VP_INDEX);
        }
        if self.vps.contains_key(&arg.vp) {
            let exists = io::ErrorKind::AlreadyExists;
            return fail(status, exists, Status::OBJECT_IN_USE);
        }
        self.vps.insert(arg.vp, Vp::new(run_page));
        Ok(())
    }
}
