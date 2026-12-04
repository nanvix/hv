// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Guest memory (docs/hvdrv.md, "Memory"): `MAP_GPA` pins memory of the VMM's and maps it into a
//! partition, as large pages wherever it can; `UNMAP_GPA` and the partition's teardown unmap it,
//! and unpin it once hv has.

use kernel::{
    alloc::kvec::PushError,
    bindings,
    mm::virt::{VmaRef, flags},
    page::PAGE_SIZE,
    prelude::*,
};

use crate::{
    helpers,
    hv_abi::{
        hypercall::{CallCode, Control, Status},
        memory::{Access, GpaPagesHeader, LARGE_PAGE_PAGES, MAP_GPA_MAX_REPS},
    },
    hypercall::Pages,
    partition::Partition,
};

/// How many pages hvdrv pins at a time, between checks for a fatal signal and chances to
/// reschedule.
const PIN_BATCH: usize = 4096;
/// The guest pages in a large page.
const LARGE: u64 = LARGE_PAGE_PAGES;
/// The most large pages that one call maps or unmaps. hv's work in a call grows with the guest
/// pages that it covers, whatever their size, and the root's CPU can't reschedule until the call
/// returns: one large page covers about as many as a call of 4 KiB pages does.
const LARGE_REPS: u16 = 1;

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

/// Pages of the VMM's, pinned for the long term, and for writing if the guest may write them.
/// Dropping them leaves them pinned, since hv may still map them: only [`Pinned::unpin`] unpins
/// them.
struct Pinned {
    pages: KVVec<*mut bindings::page>,
    writable: bool,
}

// SAFETY: The pointers only name pinned pages, which any thread may unpin.
unsafe impl Send for Pinned {}
// SAFETY: As for `Send`.
unsafe impl Sync for Pinned {}

impl Pinned {
    /// Pins the `count` pages of the caller's memory from `address`, for writing if `writable`, and
    /// otherwise for reading alone, which takes memory that the caller could make writable itself
    /// ([`could_write`]).
    fn pin(address: usize, count: usize, writable: bool) -> Result<Self> {
        let mut pinned = Self {
            pages: KVVec::with_capacity(count, GFP_KERNEL_ACCOUNT)?,
            writable,
        };
        while pinned.pages.len() < count {
            resched();
            if fatal_signal_pending() {
                pinned.unpin();
                return Err(EINTR);
            }
            let done = pinned.pages.len();
            let batch = (count - done).min(PIN_BATCH);
            let start = address + done * PAGE_SIZE;
            // SAFETY: The vector has room for `batch` more pointers.
            let result = unsafe {
                let pages = pinned.pages.as_mut_ptr().add(done);
                if writable {
                    pin_for_writing(start, batch, pages)
                } else {
                    pin_for_reading(start, batch, pages)
                }
            };
            let more = match result {
                Ok(more) => more,
                Err(error) => {
                    pinned.unpin();
                    return Err(error);
                }
            };
            // SAFETY: The batch pinned `more` pages, and stored their pointers.
            unsafe { pinned.pages.inc_len(more) };
        }
        Ok(pinned)
    }

    /// How many pages there are.
    fn len(&self) -> usize {
        self.pages.len()
    }

    /// The frame number of page `index`.
    fn frame(&self, index: usize) -> u64 {
        // SAFETY: The page is pinned.
        unsafe { helpers::hvdrv_page_to_pfn(self.pages[index]) as u64 }
    }

    /// Unpins the pages, which the guest may have written if they were pinned for writing.
    fn unpin(mut self) {
        let (pages, count) = (self.pages.as_mut_ptr(), self.pages.len());
        // SAFETY: The pages are pinned, and no partition maps them.
        unsafe { bindings::unpin_user_pages_dirty_lock(pages, count, self.writable) };
    }
}

/// Pins up to `count` pages of the caller's memory from `start` for writing, into `pages`, and
/// returns how many it pinned.
///
/// # Safety
///
/// `pages` must have room for `count` pointers.
unsafe fn pin_for_writing(
    start: usize,
    count: usize,
    pages: *mut *mut bindings::page,
) -> Result<usize> {
    let flags = bindings::FOLL_WRITE | bindings::FOLL_LONGTERM;
    // SAFETY: `pages` has room for `count` pointers.
    let result = unsafe { bindings::pin_user_pages_fast(start, count as c_int, flags, pages) };
    pin_result(result as c_long)
}

/// Pins up to `count` pages of the caller's memory from `start` for reading alone, into `pages`,
/// and returns how many it pinned, if the caller could make every one of them writable. It checks
/// that and pins them under one hold of the caller's mmap lock, so no remapping comes between.
///
/// # Safety
///
/// `pages` must have room for `count` pointers.
unsafe fn pin_for_reading(
    start: usize,
    count: usize,
    pages: *mut *mut bindings::page,
) -> Result<usize> {
    let task = current!();
    let mm = task.mm().ok_or(EFAULT)?.mmap_read_lock();
    let end = start + count * PAGE_SIZE;
    let mut address = start;
    while address < end {
        match mm.vma_lookup(address) {
            Some(vma) if could_write(vma) => address = vma.end(),
            _ => return Err(EFAULT),
        }
    }
    // SAFETY: The caller's mmap lock is held, as `pin_user_pages` needs, and `pages` has room for
    // `count` pointers.
    let result = unsafe { bindings::pin_user_pages(start, count, bindings::FOLL_LONGTERM, pages) };
    pin_result(result)
}

/// The number of pages that a pin's `result` says it pinned, or why it pinned none.
fn pin_result(result: c_long) -> Result<usize> {
    match result {
        1.. => Ok(result as usize),
        0 => Err(EFAULT),
        _ => Err(Error::from_errno(result as c_int)),
    }
}

/// The caller could make the memory that `vma` maps writable itself, so a child that maps it reads
/// only memory that its VMM could write: it's private anonymous memory, or shmem (memfds included)
/// that `vma` shares, and the mapping may still become writable. A memfd's write seals take that
/// right (`VM_MAYWRITE`) from its read-only shared mappings, and `mseal` freezes a mapping's
/// protection (`VM_SEALED`).
fn could_write(vma: &VmaRef) -> bool {
    let vma_flags = vma.flags();
    let vma = vma.as_ptr();
    // SAFETY: The VMA stays valid while the caller holds the mmap lock.
    let (anonymous, shmem, sealed) = unsafe {
        (
            helpers::hvdrv_vma_is_anonymous(vma),
            helpers::hvdrv_vma_is_shmem(vma),
            helpers::hvdrv_vma_is_sealed(vma),
        )
    };
    let shared = vma_flags & flags::SHARED != 0;
    vma_flags & flags::MAYWRITE != 0 && !sealed && if shared { shmem } else { anonymous }
}

impl Region {
    fn end(&self) -> u64 {
        self.first + self.pages.len() as u64
    }

    /// The region shares a guest page with the `count` pages from `first`.
    fn overlaps(&self, first: u64, count: u64) -> bool {
        self.first < first + count && first < self.end()
    }

    /// The 512 pages from `index` can be one large page: from a 2 MiB-aligned guest address, and
    /// physically contiguous from a 2 MiB-aligned frame.
    fn large(&self, index: usize) -> bool {
        let pages = LARGE as usize;
        let aligned = (self.first + index as u64).is_multiple_of(LARGE);
        if !aligned || index + pages > self.pages.len() {
            return false;
        }
        let frame = self.pages.frame(index);
        frame.is_multiple_of(LARGE)
            && (1..pages).all(|k| self.pages.frame(index + k) == frame + k as u64)
    }

    /// Maps the region into `partition` with `access`, through `call`, in batches of large or
    /// 4 KiB pages, with deposits as hv needs them. Returns the status of the call that failed, if
    /// one did.
    fn map(&self, partition: &Partition, access: Access, call: &Pages) -> Result<Status> {
        let count = self.pages.len();
        let mut index = 0;
        while index < count {
            resched();
            if fatal_signal_pending() {
                return Err(EINTR);
            }
            let large = self.large(index);
            let first = self.first + index as u64;
            let most = if large { LARGE_REPS } else { MAP_GPA_MAX_REPS };
            let mut reps = 0;
            while index < count && reps < most && self.large(index) == large {
                let offset = size_of::<GpaPagesHeader>() + usize::from(reps) * size_of::<u64>();
                call.write(offset, &self.pages.frame(index))?;
                index += if large { LARGE as usize } else { 1 };
                reps += 1;
            }
            let header = GpaPagesHeader {
                partition: partition.id,
                first,
                flags: access.0 | if large { GpaPagesHeader::LARGE_PAGE } else { 0 },
            };
            call.write(0, &header)?;
            let mut start = 0;
            let status = partition.deposits.call(&partition.deposited, || {
                let result = call.rep(CallCode::MAP_GPA_PAGES, reps, start);
                start = result.reps_completed();
                result
            });
            if status != Status::SUCCESS {
                return Ok(status);
            }
        }
        Ok(Status::SUCCESS)
    }

    /// Unmaps the region from `partition`: its aligned 2 MiB pieces as large pages, which clears
    /// them however they're mapped, and its unaligned ends 4 KiB at a time.
    fn unmap(&self, partition: &Partition, call: &Pages) -> Result<Status> {
        let (first, end) = (self.first, self.end());
        let (middle, tail) = (first.next_multiple_of(LARGE), end / LARGE * LARGE);
        if middle >= tail {
            return unmap(partition, call, first, end - first, false);
        }
        let pieces = [
            (first, middle - first, false),
            (middle, (tail - middle) / LARGE, true),
            (tail, end - tail, false),
        ];
        for (first, reps, large) in pieces {
            let status = unmap(partition, call, first, reps, large)?;
            if status != Status::SUCCESS {
                return Ok(status);
            }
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

/// Unmaps `reps` guest pages from `first`, or large pages, in calls of up to the most reps: of
/// 4 KiB pages, the ABI's, and of large pages, [`LARGE_REPS`].
fn unmap(
    partition: &Partition,
    call: &Pages,
    first: u64,
    reps: u64,
    large: bool,
) -> Result<Status> {
    let (step, flags, most) = if large {
        (LARGE, GpaPagesHeader::LARGE_PAGE, LARGE_REPS)
    } else {
        (1, 0, Control::MAX_REPS)
    };
    let mut done = 0;
    while done < reps {
        resched();
        let count = (reps - done).min(most.into());
        let header = GpaPagesHeader {
            partition: partition.id,
            first: first + done * step,
            flags,
        };
        call.write(0, &header)?;
        let status = call
            .rep(CallCode::UNMAP_GPA_PAGES, count as u16, 0)
            .status();
        if status != Status::SUCCESS {
            return Ok(status);
        }
        done += count;
    }
    Ok(Status::SUCCESS)
}

fn fatal_signal_pending() -> bool {
    // SAFETY: `fatal_signal_pending` only reads the current task's state.
    unsafe { helpers::hvdrv_fatal_signal_pending() }
}

/// Lets other work run on the CPU between two batches of a long call. The kernel only preempts
/// where it's told to, so a call that pins, maps, or unmaps many pages would hold its CPU
/// otherwise: under nested virtualization, mapping 256 MiB in 4 KiB pages takes about a minute.
fn resched() {
    // SAFETY: The callers run in process context and hold only mutexes, so they may sleep.
    unsafe { helpers::hvdrv_cond_resched() }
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
        let writable = access.0 & Access::WRITE.0 != 0;
        let region = Region {
            first,
            pages: Pinned::pin(address, count, writable)?,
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

    /// `UNMAP_GPA`: unmaps the regions inside the `count` guest pages from `first`, and unpins
    /// them. A region that sticks out of the range fails the call before it changes anything.
    pub(crate) fn unmap(&self, first: u64, count: u64) -> Result<Status> {
        let end = first + count;
        let mut memory = self.memory.lock();
        let GuestMemory { regions, call } = &mut *memory;
        let inside = |region: &Region| region.first >= first && region.end() <= end;
        if regions
            .iter()
            .any(|region| region.overlaps(first, count) && !inside(region))
        {
            return Err(EINVAL);
        }
        let mut index = 0;
        while index < regions.len() {
            if !regions[index].overlaps(first, count) {
                index += 1;
                continue;
            }
            let status = regions[index].unmap(self, call)?;
            if status != Status::SUCCESS {
                return Ok(status);
            }
            regions.remove(index)?.pages.unpin();
        }
        Ok(Status::SUCCESS)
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
