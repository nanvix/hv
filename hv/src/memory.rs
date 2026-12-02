// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's boot memory: the heap, which hands out the boot pool that hvloader reserved for hv, and
//! the addresses through which hv reaches physical memory.
//!
//! The heap never frees: hv allocates its long-lived structures at boot, such as the frame table
//! and the IOMMU's units, and keeps them for good. A ticket lock lets every CPU allocate.

use core::alloc::{GlobalAlloc, Layout};
use core::ptr;

use hv_abi::boot::PAGE_SIZE;
use hv_boot::bump::Bump;
use hv_boot::info::Frames;
use hv_smp::lock::{TicketLock, Unconstrained};

/// The allocator over the boot pool; `None` until [`init`] hands it the pool.
static POOL: TicketLock<Option<Bump>, Unconstrained> = TicketLock::new(None);

/// hv's heap, over [`POOL`].
struct Heap;

#[global_allocator]
static HEAP: Heap = Heap;

/// Hands the boot pool, the frames `pool` that validation located, to the heap.
pub fn init(pool: Frames) {
    let mut guard = POOL.lock();
    *guard.get_mut() = Some(Bump::new(pool.start * PAGE_SIZE, pool.end * PAGE_SIZE));
    guard.unlock();
}

/// The address through which hv reaches the physical address `phys`: hv runs on the entry page
/// tables, whose identity map covers RAM, the framebuffer, and the first 4 GiB.
pub fn virt(phys: u64) -> *mut u8 {
    phys as *mut u8
}

// SAFETY: `alloc` hands out each byte of the boot pool at most once, at a multiple of the
// requested alignment, and the pool is memory that only hv uses, which the entry page tables map
// at its identity addresses. Allocations live for good, so `dealloc` has nothing to do.
unsafe impl GlobalAlloc for Heap {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let mut guard = POOL.lock();
        let block = guard
            .get_mut()
            .as_mut()
            .and_then(|pool| pool.alloc(layout.size() as u64, layout.align() as u64));
        guard.unlock();
        block.map_or(ptr::null_mut(), |start| start as *mut u8)
    }

    unsafe fn dealloc(&self, _block: *mut u8, _layout: Layout) {}
}
