// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::alloc::{Layout, alloc_zeroed, dealloc};

use super::*;
use crate::regs::sim::host_clflush;

const PAGE: Layout = match Layout::from_size_align(0x1000, 0x1000) {
    Ok(layout) => layout,
    Err(_) => panic!("page layout"),
};

/// Writes and reads entries of a host page that the memory reaches as frame 0x7000, without
/// write-backs, and with them if the host has `clflush`.
#[test]
fn reaches_frames_through_the_offset() {
    for flush in [false, host_clflush()] {
        // SAFETY: `PAGE` isn't zero-sized.
        let page = unsafe { alloc_zeroed(PAGE) };
        assert!(!page.is_null(), "out of memory");
        let frame = 0x7000;
        // SAFETY: the page is the test's, mapped at `frame` plus the offset, and the memory
        // flushes only where CPUID reports `clflush`.
        let mut mem = unsafe { VtdMem::new((page as u64).wrapping_sub(frame), flush) };
        mem.adopt(frame);
        for i in 0..512 {
            mem.write(frame, i, (i << 12) | 3);
        }
        for i in 0..512 {
            assert_eq!(mem.read(frame, i), (i << 12) | 3);
            // SAFETY: entry `i` lies in the page.
            let raw = unsafe { page.cast::<u64>().add(i as usize).read() };
            assert_eq!(raw, (i << 12) | 3);
        }
        mem.forget(frame);
        // SAFETY: the page came from `alloc_zeroed` with `PAGE`.
        unsafe { dealloc(page, PAGE) };
    }
}
