// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP port's takes of a partition's pool frames.

extern crate std;

use std::alloc::{Layout, alloc_zeroed};

use hv_mm::region::{Region, RegionKind};
use hv_mm::table::FrameTable;
use hv_paging::mem::DirectMem;

use super::*;

/// The partition that the tests take frames for.
const PARTITION: u16 = 1;

/// A pool of RAM frames 0..0x10, in a buffer that the tests never free, with `deposits` deposited
/// in order, so that the last is on top of its free frames.
fn pool(deposits: &[u64]) -> Frames {
    let layout = Layout::from_size_align(0x1_0000, 0x1000).unwrap();
    // SAFETY: the layout has a nonzero size.
    let base = unsafe { alloc_zeroed(layout) };
    assert!(!base.is_null());
    let regions = [Region {
        start: 0,
        pages: 0x10,
        kind: RegionKind::Ram,
    }];
    // SAFETY: the pool zeroes only RAM frames 0..0x10, which the buffer holds at their address plus
    // its base, and nothing else uses them meanwhile.
    let memory = unsafe { DirectMem::new(base as u64) };
    let mut frames = Frames::new(FrameTable::new(&regions, 1 << 24), 0x10, memory);
    for &frame in deposits {
        assert_eq!(frames.deposit(frame), Ok(()));
    }
    frames
}

#[test]
fn a_take_passes_over_frame_0_and_leaves_it_on_top() {
    let mut frames = pool(&[1, 2, 0]);
    assert_eq!(take_one(&mut frames, PARTITION), Some(2));
    assert_eq!(take_one(&mut frames, PARTITION), Some(1));
    assert_eq!(take_one(&mut frames, PARTITION), None);
    // Frame 0 is still free, on top, where the root can withdraw it.
    assert_eq!(frames.withdraw(), Ok(0));
}

#[test]
fn a_vps_frames_come_from_below_frame_0() {
    let mut frames = pool(&[1, 2, 3, 4, 0]);
    assert_eq!(take_frames(&mut frames, PARTITION), Some([4, 3, 2, 1]));
    assert_eq!(take_frames(&mut frames, PARTITION), None);
}
