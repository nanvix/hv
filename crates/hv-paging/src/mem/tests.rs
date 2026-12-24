// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

extern crate std;
use std::alloc::{Layout, alloc_zeroed, dealloc};

#[test]
fn bump_hands_out_each_frame_once_in_order() {
    let mut bump = Bump::new(0x10_0000, 2).unwrap();
    assert_eq!(bump.left(), 2);
    assert_eq!(bump.alloc(), Some(0x10_0000));
    bump.release(0x10_0000);
    assert_eq!(bump.alloc(), Some(0x10_1000));
    assert_eq!(bump.left(), 0);
    assert_eq!(bump.alloc(), None);
}

#[test]
fn bump_needs_an_aligned_range_in_the_address_space() {
    assert!(Bump::new(0x10_0800, 1).is_none());
    assert!(Bump::new(0xffff_ffff_ffff_f000, 1).is_none());
    let mut last = Bump::new(0xffff_ffff_ffff_e000, 1).unwrap();
    assert_eq!(last.alloc(), Some(0xffff_ffff_ffff_e000));
    assert_eq!(last.alloc(), None);
    assert_eq!(Bump::new(0, 0).map(|bump| bump.left()), Some(0));
}

#[test]
fn direct_mem_reaches_each_frame_at_its_offset() {
    let layout = Layout::from_size_align(0x2000, 0x1000).unwrap();
    // SAFETY: the layout has a nonzero size.
    let base = unsafe { alloc_zeroed(layout) } as u64;
    assert_ne!(base, 0);
    // SAFETY: frames 0x1000 and 0x2000, the only ones that the memory adopts, are the buffer.
    let mut mem = unsafe { DirectMem::new(base - 0x1000) };
    mem.adopt(0x1000);
    mem.adopt(0x2000);
    mem.write(0x1000, 0, 7);
    mem.write(0x2000, 511, 9);
    assert_eq!(mem.read(0x1000, 0), 7);
    assert_eq!(mem.read(0x1000, 1), 0);
    assert_eq!(mem.read(0x2000, 511), 9);
    // SAFETY: the buffer holds 1024 entries, and the memory doesn't write them anymore.
    let entries = unsafe { std::slice::from_raw_parts(base as *const u64, 1024) };
    assert_eq!((entries[0], entries[1023]), (7, 9));
    mem.forget(0x1000);
    mem.forget(0x2000);
    // SAFETY: `alloc_zeroed` allocated the buffer with this layout.
    unsafe { dealloc(base as *mut u8, layout) };
}

#[test]
fn direct_load_reads_through_the_same_mapping() {
    let layout = Layout::from_size_align(0x1000, 0x1000).unwrap();
    // SAFETY: the layout has a nonzero size.
    let base = unsafe { alloc_zeroed(layout) } as u64;
    assert_ne!(base, 0);
    // SAFETY: frame 0x5000, the only one that the memory adopts, is the buffer.
    let mut mem = unsafe { DirectMem::new(base - 0x5000) };
    mem.adopt(0x5000);
    mem.write(0x5000, 3, 0x1234);
    // SAFETY: the loads below reach only frame 0x5000, which stays the buffer.
    let loads = unsafe { mem.loads() };
    assert_eq!((loads.load(0x5000, 3), loads.load(0x5000, 4)), (0x1234, 0));
    mem.write(0x5000, 3, 7);
    assert_eq!(loads.load(0x5000, 3), 7);
    mem.forget(0x5000);
    // SAFETY: `alloc_zeroed` allocated the buffer with this layout.
    unsafe { dealloc(base as *mut u8, layout) };
}

#[test]
fn direct_ram_loads_words_at_their_address_plus_the_offset() {
    let layout = Layout::from_size_align(0x1000, 0x1000).unwrap();
    // SAFETY: the layout has a nonzero size.
    let base = unsafe { alloc_zeroed(layout) } as u64;
    assert_ne!(base, 0);
    let words = base as *mut u64;
    // SAFETY: the loads below reach only frame 0x7000, which is the buffer.
    let ram = unsafe { DirectRam::new(base - 0x7000) };
    // SAFETY: words 3 and 511 are in the buffer.
    unsafe { words.add(3).write(0x1122_3344_5566_7788) };
    assert_eq!(ram.load_ram(0x7018), 0x1122_3344_5566_7788);
    assert_eq!(ram.load_ram(0x7000), 0);
    // SAFETY: as above.
    unsafe { words.add(511).write(9) };
    assert_eq!(ram.load_ram(0x7ff8), 9);
    // SAFETY: `alloc_zeroed` allocated the buffer with this layout.
    unsafe { dealloc(base as *mut u8, layout) };
}

#[test]
fn bump_hands_out_runs_of_contiguous_frames() {
    let mut bump = Bump::new(0x10_0000, 4).unwrap();
    assert_eq!(bump.alloc(), Some(0x10_0000));
    assert_eq!(bump.alloc_run(2), Some(0x10_1000));
    assert_eq!(bump.alloc_run(2), None);
    assert_eq!(bump.left(), 1);
    assert_eq!(bump.alloc(), Some(0x10_3000));
}
