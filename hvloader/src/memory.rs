//! Page allocations. They're all `EfiLoaderData`, and UEFI identity-maps memory, so a pointer is
//! also a physical address.

use core::ptr::NonNull;
use core::{mem, slice};

use hv_abi::boot::{PAGE_SIZE, PhysRange};
use uefi::boot::{self, AllocateType, MemoryType};

use crate::error::{Context, Result};

/// Zeroed pages, freed on drop unless kept.
pub struct Pages {
    base: NonNull<u8>,
    count: usize,
}

impl Pages {
    /// Allocates pages for `size` bytes, and at least one page.
    pub fn allocate(size: u64) -> Result<Self> {
        let count = page_count(size);
        let base = allocate(size, AllocateType::AnyPages)?;
        // SAFETY: the allocation spans `count` pages that nothing else references.
        unsafe { base.write_bytes(0, count * PAGE_SIZE as usize) };
        Ok(Self { base, count })
    }

    pub fn base(&self) -> u64 {
        self.base.as_ptr() as u64
    }

    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        // SAFETY: the pages are allocated, initialized, and referenced only through `self`.
        unsafe { slice::from_raw_parts_mut(self.base.as_ptr(), self.count * PAGE_SIZE as usize) }
    }

    /// Keeps the pages allocated for hv, and returns their base.
    pub fn keep(self) -> u64 {
        let base = self.base();
        mem::forget(self);
        base
    }
}

impl Drop for Pages {
    fn drop(&mut self) {
        // SAFETY: the pages came from `allocate_pages`, and no reference to them outlives `self`.
        // A failure leaks loader data, which the next OS reclaims anyway.
        let _ = unsafe { boot::free_pages(self.base, self.count) };
    }
}

/// Reserves pages for `size` bytes that hvloader leaves untouched, below `limit` if any (the
/// highest address that they may include).
pub fn reserve(size: u64, limit: Option<u64>) -> Result<PhysRange> {
    let kind = limit.map_or(AllocateType::AnyPages, AllocateType::MaxAddress);
    let base = allocate(size, kind)?;
    Ok(PhysRange {
        base: base.as_ptr() as u64,
        size: page_count(size) as u64 * PAGE_SIZE,
    })
}

fn allocate(size: u64, kind: AllocateType) -> Result<NonNull<u8>> {
    boot::allocate_pages(kind, MemoryType::LOADER_DATA, page_count(size))
        .context(format_args!("allocating {size} bytes"))
}

fn page_count(size: u64) -> usize {
    size.div_ceil(PAGE_SIZE).max(1) as usize
}
