//! Page allocations. They're all `EfiLoaderData`, and UEFI identity-maps memory, so a pointer is
//! also a physical address.

use alloc::vec::Vec;
use core::ptr::NonNull;
use core::{mem, slice};

use hv_abi::boot::{PAGE_SIZE, PhysRange};
use uefi::boot::{self, AllocateType, MemoryType};

use crate::error::{Context, Result};

/// Pages that the firmware allocated, freed on drop. Nothing writes what they hold, except through
/// [`Pages`], which zeroes them first, and `persist::clear`, which zeroes the persistent log region's
/// magic for a one-shot `fresh`; [`Allocation::bytes`] reads the region as hvloader found it.
pub struct Allocation {
    base: NonNull<u8>,
    count: usize,
}

impl Allocation {
    /// Allocates `count` pages at `base`, or anywhere without one, and leaves what they hold.
    pub fn keep(base: Option<u64>, count: usize) -> Result<Self> {
        let kind = base.map_or(AllocateType::AnyPages, AllocateType::Address);
        Self::new(kind, count).context(format_args!("allocating {count} pages"))
    }

    fn new(kind: AllocateType, count: usize) -> uefi::Result<Self> {
        let base = boot::allocate_pages(kind, MemoryType::LOADER_DATA, count)?;
        Ok(Self { base, count })
    }

    pub fn base(&self) -> u64 {
        self.base.as_ptr() as u64
    }

    /// The pages, as a range.
    pub fn range(&self) -> PhysRange {
        PhysRange {
            base: self.base(),
            size: self.count as u64 * PAGE_SIZE,
        }
    }

    /// What the pages hold, which may be anything that was in memory before.
    pub fn bytes(&self) -> &[u8] {
        // SAFETY: the pages are this allocation's, mapped while boot services run, and nothing
        // writes them while `self` is borrowed; any byte is a valid `u8`.
        unsafe { slice::from_raw_parts(self.base.as_ptr(), self.count * PAGE_SIZE as usize) }
    }

    /// The first of the pages' bytes, to write them through.
    pub fn as_mut_ptr(&mut self) -> *mut u8 {
        self.base.as_ptr()
    }
}

impl Drop for Allocation {
    fn drop(&mut self) {
        // SAFETY: the pages came from `allocate_pages`, and no reference to them outlives `self`.
        // A failure leaks loader data, which the next OS reclaims anyway.
        let _ = unsafe { boot::free_pages(self.base, self.count) };
    }
}

/// Zeroed pages, freed on drop.
pub struct Pages(Allocation);

impl Pages {
    /// Allocates pages for `size` bytes, and at least one page.
    pub fn allocate(size: u64) -> Result<Self> {
        Self::allocate_below(size, None)
    }

    /// Allocates pages for `size` bytes below `limit` if any (the highest address that they may
    /// include).
    pub fn allocate_below(size: u64, limit: Option<u64>) -> Result<Self> {
        let count = page_count(size);
        let kind = limit.map_or(AllocateType::AnyPages, AllocateType::MaxAddress);
        let allocation =
            Allocation::new(kind, count).context(format_args!("allocating {size} bytes"))?;
        // SAFETY: the allocation spans `count` pages that nothing else references.
        unsafe { allocation.base.write_bytes(0, count * PAGE_SIZE as usize) };
        Ok(Self(allocation))
    }

    pub fn base(&self) -> u64 {
        self.0.base()
    }

    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        let Allocation { base, count } = self.0;
        // SAFETY: the pages are allocated, initialized, and referenced only through `self`.
        unsafe { slice::from_raw_parts_mut(base.as_ptr(), count * PAGE_SIZE as usize) }
    }
}

impl From<Pages> for Allocation {
    fn from(pages: Pages) -> Self {
        pages.0
    }
}

/// The pages that hvloader allocates for hv. Unless the hand-over completes, they're freed on drop,
/// so a failure that returns to the firmware leaves none of them allocated.
#[derive(Default)]
pub struct Handover(Vec<Allocation>);

impl Handover {
    /// Takes `pages` into the hand-over, and returns them as a range.
    pub fn add(&mut self, pages: impl Into<Allocation>) -> PhysRange {
        let allocation = pages.into();
        let range = allocation.range();
        self.0.push(allocation);
        range
    }

    /// Leaves every page allocated, for hv, which owns them from now on, and its own list too, so
    /// that it calls no boot service: hvloader completes the hand-over after it reads the memory map
    /// that hv gets.
    pub fn complete(self) {
        mem::forget(self);
    }
}

fn page_count(size: u64) -> usize {
    size.div_ceil(PAGE_SIZE).max(1) as usize
}
