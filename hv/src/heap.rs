// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A bump heap for the VT-d trial: hv-iommu's `Vec`s need a global allocator, which hv doesn't
//! have yet. It never frees.

use core::alloc::{GlobalAlloc, Layout};
use core::ptr::null_mut;
use core::sync::atomic::{AtomicUsize, Ordering};

const SIZE: usize = 0x1_0000;

static mut HEAP: [u8; SIZE] = [0; SIZE];

static NEXT: AtomicUsize = AtomicUsize::new(0);

struct Heap;

// SAFETY: every allocation is a distinct, aligned range of `HEAP`, and none is ever reused.
unsafe impl GlobalAlloc for Heap {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let base = (&raw mut HEAP) as usize;
        let mut next = NEXT.load(Ordering::Relaxed);
        loop {
            let start = (base + next).next_multiple_of(layout.align());
            let end = start + layout.size();
            if end > base + SIZE {
                return null_mut();
            }
            match NEXT.compare_exchange(next, end - base, Ordering::Relaxed, Ordering::Relaxed) {
                Ok(_) => return start as *mut u8,
                Err(current) => next = current,
            }
        }
    }

    unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
}

#[global_allocator]
static ALLOCATOR: Heap = Heap;
