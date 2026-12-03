// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Guest memory (docs/hvdrv.md, "Memory"): `MAP_GPA` pins memory of the VMM's and maps it into a
//! partition, 4 KiB at a time so far; the partition's teardown unmaps it, and unpins it once hv
//! has.

use kernel::{alloc::kvec::PushError, bindings, page::PAGE_SIZE, prelude::*};

use crate::{
    helpers,
    hv_abi::{
        hypercall::{CallCode, Control, Status},
        memory::{Access, GpaPagesHeader, MAP_GPA_MAX_REPS},
    },
    hypercall::Pages,
    partition::Partition,
};

/// How many pages hvdrv pins at a time, between checks for a fatal signal.
const PIN_BATCH: usize = 4096;

/// A partition's guest memory: the regions that `MAP_GPA` mapped, in no order, and the pages of the
/// calls that map and unmap them, which the partition keeps so that its teardown needs no memory.
pub(crate) struct GuestMemory {
    regions: KVec<Region>,
    call: Pages,
}

impl GuestMemory {
    pub(crate) fn new() -> Result<Self> {
        Ok(Self {
            regions: KVec::new(),
            call: Pages::new()?,
        })
    }
}

/// A mapping that `MAP_GPA` made: the guest pages from `first`, and the pages pinned behind them.
struct Region {
    first: u64,
    pages: Pinned,
}

/// Pages of the VMM's, pinned for writing and for the long term. Dropping them leaves them pinned,
/// since hv may still map them: only [`Pinned::unpin`] unpins them.
struct Pinned(KVVec<*mut bindings::page>);

// SAFETY: The pointers only name pinned pages, which any thread may unpin.
unsafe impl Send for Pinned {}
// SAFETY: As for `Send`.
unsafe impl Sync for Pinned {}

impl Pinned {
    /// Pins the `count` pages of the caller's memory from `address`.
    fn pin(address: usize, count: usize) -> Result<Self> {
        let mut pinned = Self(KVVec::with_capacity(count, GFP_KERNEL_ACCOUNT)?);
        while pinned.0.len() < count {
            if fatal_signal_pending() {
                pinned.unpin();
                return Err(EINTR);
            }
            let done = pinned.0.len();
            let batch = (count - done).min(PIN_BATCH);
            let flags = bindings::FOLL_WRITE | bindings::FOLL_LONGTERM;
            // SAFETY: The vector has room for `batch` more pointers.
            let result = unsafe {
                let pages = pinned.0.as_mut_ptr().add(done);
                let start = address + done * PAGE_SIZE;
                bindings::pin_user_pages_fast(start, batch as c_int, flags, pages)
            };
            if result <= 0 {
                pinned.unpin();
                return Err(if result < 0 {
                    Error::from_errno(result)
                } else {
                    EFAULT
                });
            }
            // SAFETY: `pin_user_pages_fast` pinned `result` more pages, and stored their pointers.
            unsafe { pinned.0.inc_len(result as usize) };
        }
        Ok(pinned)
    }

    /// The frame number of page `index`.
    fn frame(&self, index: usize) -> u64 {
        // SAFETY: The page is pinned.
        unsafe { helpers::hvdrv_page_to_pfn(self.0[index]) as u64 }
    }

    /// Unpins the pages, which the guest may have written.
    fn unpin(mut self) {
        // SAFETY: The pages are pinned, and no partition maps them.
        unsafe { bindings::unpin_user_pages_dirty_lock(self.0.as_mut_ptr(), self.0.len(), true) };
    }
}

impl Region {
    fn end(&self) -> u64 {
        self.first + self.pages.0.len() as u64
    }

    /// The region shares a guest page with the `count` pages from `first`.
    fn overlaps(&self, first: u64, count: u64) -> bool {
        self.first < first + count && first < self.end()
    }

    /// Maps the region into `partition` with `access`, through `call`, in batches of 4 KiB pages,
    /// with deposits as hv needs them. Returns the status of the call that failed, if one did.
    fn map(&self, partition: &Partition, access: Access, call: &Pages) -> Result<Status> {
        let count = self.pages.0.len();
        let mut index = 0;
        while index < count {
            if fatal_signal_pending() {
                return Err(EINTR);
            }
            let reps = (count - index).min(MAP_GPA_MAX_REPS.into());
            for rep in 0..reps {
                let offset = size_of::<GpaPagesHeader>() + rep * size_of::<u64>();
                call.write(offset, &self.pages.frame(index + rep))?;
            }
            let first = self.first + index as u64;
            let header = GpaPagesHeader {
                partition: partition.id,
                first,
                flags: access.0,
            };
            call.write(0, &header)?;
            let mut start = 0;
            let status = partition.deposits.call(&partition.deposited, || {
                let result = call.rep(CallCode::MAP_GPA_PAGES, reps as u16, start);
                start = result.reps_completed();
                result.status()
            });
            if status != Status::SUCCESS {
                return Ok(status);
            }
            index += reps;
        }
        Ok(Status::SUCCESS)
    }

    /// Unmaps the region from `partition`, 4 KiB at a time.
    fn unmap(&self, partition: &Partition, call: &Pages) -> Result<Status> {
        let count = self.pages.0.len() as u64;
        let mut done = 0;
        while done < count {
            let reps = (count - done).min(Control::MAX_REPS.into());
            let header = GpaPagesHeader {
                partition: partition.id,
                first: self.first + done,
                flags: 0,
            };
            call.write(0, &header)?;
            let status = call.rep(CallCode::UNMAP_GPA_PAGES, reps as u16, 0).status();
            if status != Status::SUCCESS {
                return Ok(status);
            }
            done += reps;
        }
        Ok(Status::SUCCESS)
    }

    /// Unmaps the region and unpins its pages. If hv doesn't unmap them, which its ABI doesn't
    /// allow, they stay pinned, and this returns false.
    fn release(self, partition: &Partition, call: &Pages) -> bool {
        match self.unmap(partition, call) {
            Ok(Status::SUCCESS) => {
                self.pages.unpin();
                true
            }
            result => {
                pr_err!(
                    "can't unmap guest pages {:#x}..{:#x} of partition {}: status {:#x}\n",
                    self.first,
                    self.end(),
                    partition.id.0,
                    result.map_or(0, |status| status.0)
                );
                false
            }
        }
    }
}

fn fatal_signal_pending() -> bool {
    // SAFETY: `fatal_signal_pending` only reads the current task's state.
    unsafe { helpers::hvdrv_fatal_signal_pending() }
}

impl Partition {
    /// `MAP_GPA`: pins the `count` pages of the caller's memory from `address`, and maps them to the
    /// guest pages from `first`, with `access`. Returns the status of the call that failed, if one
    /// did; then nothing of the range stays mapped or pinned.
    pub(crate) fn map(
        &self,
        first: u64,
        address: usize,
        count: usize,
        access: Access,
    ) -> Result<Status> {
        let mut memory = self.memory.lock();
        let GuestMemory { regions, call } = &mut *memory;
        if regions
            .iter()
            .any(|region| region.overlaps(first, count as u64))
        {
            return Err(EEXIST);
        }
        // The region's slot comes first: hvdrv tracks every region that it maps, or unmaps it.
        regions.reserve(1, GFP_KERNEL)?;
        let region = Region {
            first,
            pages: Pinned::pin(address, count)?,
        };
        match region.map(self, access, call) {
            Ok(Status::SUCCESS) => match regions.push_within_capacity(region) {
                Ok(()) => Ok(Status::SUCCESS),
                Err(PushError(region)) => {
                    region.release(self, call);
                    Err(ENOMEM)
                }
            },
            // hv's unmap can't fail, so nothing of the range stays mapped or pinned; if it did,
            // the region would stay pinned.
            result => {
                region.release(self, call);
                result
            }
        }
    }

    /// Unmaps every region and unpins it, for the partition's teardown, with the partition's call
    /// pages. Returns false if a region stays mapped, which hv's ABI doesn't allow.
    pub(crate) fn unmap_all(&self) -> bool {
        let mut memory = self.memory.lock();
        let GuestMemory { regions, call } = &mut *memory;
        let mut released = true;
        for region in regions.drain_all() {
            released &= region.release(self, call);
        }
        released
    }
}
