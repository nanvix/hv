// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Pinning user memory, as hvdrv pins a child's RAM before it maps it (docs/PLAN.md §4.5).

use kernel::{bindings, prelude::*, uaccess::UserSlice};

use crate::{shim, uapi};

/// Pages in a 2 MiB large page.
const LARGE_PAGES: usize = 512;

/// The pages that a file pinned, which it unpins on `UNPIN` or when it's closed.
pub(crate) struct Pinned(KVVec<*mut bindings::page>);

// SAFETY: Pinned pages can be accessed and unpinned from any task.
unsafe impl Send for Pinned {}

impl Pinned {
    pub(crate) fn new() -> Self {
        Self(KVVec::new())
    }

    /// Pins the range that `user` names for writing and for the long term, as hvdrv pins child
    /// RAM. It counts the pages that hold the test's pattern and marks each page, so the test
    /// sees that the module reached its pages. A failed `PIN` leaves nothing pinned.
    pub(crate) fn pin(&mut self, user: UserSlice) -> Result<isize> {
        let (mut reader, mut writer) = user.reader_writer();
        let request: uapi::PinRange = reader.read()?;
        // Only `addr` and `len` are inputs: the outputs start at zero, whatever the caller passed.
        let mut range = uapi::PinRange {
            addr: request.addr,
            len: request.len,
            ..Default::default()
        };
        if !self.0.is_empty() {
            return Err(EBUSY);
        }
        let page_size = uapi::PAGE_SIZE as u64;
        let count = range.len / page_size;
        if !range.addr.is_multiple_of(page_size)
            || !range.len.is_multiple_of(page_size)
            || count == 0
            || count > uapi::MAX_PIN_PAGES
        {
            return Err(EINVAL);
        }
        let count = count as usize;
        let mut pages = KVVec::from_elem(core::ptr::null_mut(), count, GFP_KERNEL)?;
        let mut pfns = KVVec::from_elem(0, count, GFP_KERNEL)?;
        // SAFETY: `pages` has room for `count` page pointers.
        let pinned = unsafe {
            bindings::pin_user_pages_fast(
                range.addr as c_ulong,
                count as c_int,
                bindings::FOLL_WRITE | bindings::FOLL_LONGTERM,
                pages.as_mut_ptr(),
            )
        };
        pages.truncate(usize::try_from(pinned).unwrap_or(0));
        // From here on, dropping `self.0` unpins the pages.
        self.0 = pages;
        if pinned < 0 {
            return Err(Error::from_errno(pinned));
        }
        if self.0.len() != count {
            self.unpin();
            return Err(EFAULT);
        }
        for (index, (&page, pfn)) in self.0.iter().zip(pfns.iter_mut()).enumerate() {
            let tag = index as u64;
            // SAFETY: `page` is pinned, and the words are within it.
            unsafe {
                if shim::read_word(page, 0) == uapi::PATTERN ^ tag {
                    range.matched += 1;
                }
                shim::write_word(page, 8, uapi::MARKER ^ tag);
            }
            // SAFETY: `page` is pinned.
            let order = unsafe { shim::hv_spike_folio_order(page) };
            range.max_order = range.max_order.max(order.into());
            // SAFETY: `page` is pinned.
            *pfn = unsafe { shim::hv_spike_page_to_pfn(page) };
        }
        range.pages = count as u64;
        range.large = large_chunks(range.addr as usize / uapi::PAGE_SIZE, &pfns);
        if let Err(error) = writer.write(&range) {
            self.unpin();
            return Err(error);
        }
        Ok(0)
    }

    /// Unpins the pages, as dirty, and returns how many there were.
    pub(crate) fn unpin(&mut self) -> isize {
        let count = self.0.len();
        if count != 0 {
            // SAFETY: `pin_user_pages_fast` pinned the pages, and nothing uses them afterwards.
            unsafe { bindings::unpin_user_pages_dirty_lock(self.0.as_mut_ptr(), count, true) };
            self.0.clear();
        }
        count as isize
    }
}

impl Drop for Pinned {
    fn drop(&mut self) {
        self.unpin();
    }
}

/// Counts the 2 MiB chunks, at 2 MiB-aligned addresses, of the pages from virtual page number
/// `first`, whose frames are `pfns`, that have contiguous and 2 MiB-aligned frames, so that one
/// large-page entry of `MapGpaPages` can map each.
fn large_chunks(first: usize, pfns: &[usize]) -> u64 {
    let skip = (LARGE_PAGES - first % LARGE_PAGES) % LARGE_PAGES;
    pfns.get(skip..)
        .unwrap_or_default()
        .chunks_exact(LARGE_PAGES)
        .filter(|chunk| {
            let base = chunk[0];
            base % LARGE_PAGES == 0 && chunk.iter().zip(base..).all(|(&pfn, frame)| pfn == frame)
        })
        .count() as u64
}
