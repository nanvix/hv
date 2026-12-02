// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The global allocator: a bump allocator over a static arena. The probe allocates a few words and
//! never needs memory back.

use core::alloc::{GlobalAlloc, Layout};
use core::cell::UnsafeCell;
use core::ptr;
use core::sync::atomic::{AtomicUsize, Ordering};

const ARENA_SIZE: usize = 64 * 1024;

#[repr(C, align(4096))]
struct Arena(UnsafeCell<[u8; ARENA_SIZE]>);

// SAFETY: the arena is only reached through `Bump::alloc`, which hands out disjoint ranges.
unsafe impl Sync for Arena {}

static ARENA: Arena = Arena(UnsafeCell::new([0; ARENA_SIZE]));

struct Bump {
    /// The offset of the arena's first unallocated byte.
    next: AtomicUsize,
}

#[global_allocator]
static HEAP: Bump = Bump {
    next: AtomicUsize::new(0),
};

// SAFETY: `alloc` returns null or a range of `layout.size()` bytes inside the arena, aligned to
// `layout.align()`, that no other allocation overlaps, because the offset only grows.
unsafe impl GlobalAlloc for Bump {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let base = ARENA.0.get().cast::<u8>();
        let start =
            |next: usize| (base.addr() + next).next_multiple_of(layout.align()) - base.addr();
        let reserved = self
            .next
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |next| {
                let end = start(next).checked_add(layout.size())?;
                (end <= ARENA_SIZE).then_some(end)
            });
        match reserved {
            // SAFETY: `start(next) + layout.size() <= ARENA_SIZE`, so the range is in the arena.
            Ok(next) => unsafe { base.add(start(next)) },
            Err(_) => ptr::null_mut(),
        }
    }

    unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
}
