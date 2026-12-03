// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

extern crate std;
use hv_paging::mem::DirectMem;
use std::alloc::{self, Layout};
use std::vec::Vec;

const MAXPHYADDR: u64 = 39;

/// A pool of frames for tables, which hands them out and takes them back: a heap buffer that
/// stands for the physical frames from `BASE` on.
struct Pool {
    buffer: *mut u8,
    frames: u64,
    free: Vec<u64>,
}

const BASE: u64 = 0x10_0000_0000;

impl Pool {
    fn new(frames: u64) -> Pool {
        // SAFETY: the buffer has at least one frame.
        let buffer = unsafe { alloc::alloc_zeroed(Pool::layout(frames)) };
        assert!(!buffer.is_null());
        let free = (0..frames).rev().map(|k| BASE + k * 0x1000).collect();
        Pool {
            buffer,
            frames,
            free,
        }
    }

    fn layout(frames: u64) -> Layout {
        Layout::from_size_align((frames.max(1) * 0x1000) as usize, 0x1000).unwrap()
    }

    fn child(&mut self, guest_pat: bool) -> Result<ChildEpt<DirectMem>, NoMemory> {
        // SAFETY: the pool hands out only the buffer's frames, which the tables alone use.
        let mem = unsafe { DirectMem::new((self.buffer as u64).wrapping_sub(BASE)) };
        ChildEpt::new(mem, self, MAXPHYADDR, guest_pat)
    }

    /// The number of frames that tables hold.
    fn used(&self) -> usize {
        self.frames as usize - self.free.len()
    }
}

impl FrameAlloc for Pool {
    fn alloc(&mut self) -> Option<u64> {
        self.free.pop()
    }

    fn release(&mut self, frame: u64) {
        self.free.push(frame);
    }
}

impl Drop for Pool {
    fn drop(&mut self) {
        // SAFETY: `new` allocated the buffer with this layout.
        unsafe { alloc::dealloc(self.buffer, Pool::layout(self.frames)) };
    }
}

#[test]
fn a_new_address_space_maps_nothing() {
    let mut pool = Pool::new(1);
    let ept = pool.child(true).unwrap();
    assert_eq!((ept.root(), pool.used()), (BASE, 1));
    assert!(ept.is_empty());
    for gfn in [0, 1, MAX_GFN - 1, MAX_GFN, u64::MAX] {
        assert_eq!(ept.lookup(gfn), None);
    }
    ept.destroy(&mut pool);
    assert_eq!(pool.used(), 0);
}

#[test]
fn an_address_space_needs_a_root_table() {
    let mut pool = Pool::new(0);
    assert_eq!(pool.child(false).err(), Some(NoMemory));
}
