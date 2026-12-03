//! Page allocations. They're all `EfiLoaderData`, and UEFI identity-maps memory, so a pointer is
//! also a physical address.

use alloc::vec::Vec;
use core::ptr::NonNull;
use core::{mem, slice};

use hv_abi::boot::{PAGE_SIZE, PhysRange};
use uefi::boot::{self, AllocateType, MemoryType};

use crate::error::{Context, Result};

/// Pages, freed on drop: zeroed, unless [`Pages::keep`] leaves what they hold.
pub struct Pages {
    base: NonNull<u8>,
    count: usize,
}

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
        let base = boot::allocate_pages(kind, MemoryType::LOADER_DATA, count)
            .context(format_args!("allocating {size} bytes"))?;
        // SAFETY: the allocation spans `count` pages that nothing else references.
        unsafe { base.write_bytes(0, count * PAGE_SIZE as usize) };
        Ok(Self { base, count })
    }

    /// Allocates `count` pages at `base`, or anywhere without one, and leaves what they hold.
    pub fn keep(base: Option<u64>, count: usize) -> Result<Self> {
        let kind = base.map_or(AllocateType::AnyPages, AllocateType::Address);
        let base = boot::allocate_pages(kind, MemoryType::LOADER_DATA, count)
            .context(format_args!("allocating {count} pages"))?;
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

    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        // SAFETY: the pages are allocated, and referenced only through `self`. They hold zeros, or
        // whatever bytes RAM held, which any `u8` accepts.
        unsafe { slice::from_raw_parts_mut(self.base.as_ptr(), self.count * PAGE_SIZE as usize) }
    }
}

impl Drop for Pages {
    fn drop(&mut self) {
        // SAFETY: the pages came from `allocate_pages`, and no reference to them outlives `self`.
        // A failure leaks loader data, which the next OS reclaims anyway.
        let _ = unsafe { boot::free_pages(self.base, self.count) };
    }
}

/// The pages that hvloader allocates for hv. Unless the hand-over completes, they're freed on drop,
/// so a failure that returns to the firmware leaves none of them allocated.
#[derive(Default)]
pub struct Handover(Vec<Pages>);

impl Handover {
    /// Takes `pages` into the hand-over, and returns them as a range.
    pub fn add(&mut self, pages: Pages) -> PhysRange {
        let range = pages.range();
        self.0.push(pages);
        range
    }

    /// Leaves every page allocated, for hv, which owns them from now on. It frees its own list
    /// through boot services, so it runs before ExitBootServices.
    pub fn complete(self) {
        self.0.into_iter().for_each(mem::forget);
    }
}

fn page_count(size: u64) -> usize {
    size.div_ceil(PAGE_SIZE).max(1) as usize
}
