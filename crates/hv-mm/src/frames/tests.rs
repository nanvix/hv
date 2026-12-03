// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::region::{Region, RegionKind};

/// Frames with RAM at frames 0..0x100 and hv's memory at 0x100..0x200.
fn frames() -> Frames {
    let region = |start, pages, kind| Region { start, pages, kind };
    let regions = [
        region(0, 0x100, RegionKind::Ram),
        region(0x100, 0x100, RegionKind::Hv),
    ];
    Frames::new(FrameTable::new(&regions, 1 << 24))
}

#[test]
fn share_and_unshare_move_root_frames() {
    let mut frames = frames();
    assert_eq!(frames.share(0x10, 3), Ok(()));
    assert_eq!(frames.table().owner(0x10), Owner::Shared { child: 3 });
    assert_eq!(frames.table().owner(0x11), Owner::Root);
    assert_eq!(frames.share(0x10, 3), Err(Error::Invalid));
    assert_eq!(frames.share(0x10, 4), Err(Error::Invalid));
    assert_eq!(frames.unshare(0x10, 4), Err(Error::Invalid));
    assert_eq!(frames.unshare(0x10, 3), Ok(()));
    assert_eq!(frames.table().owner(0x10), Owner::Root);
    assert_eq!(frames.unshare(0x10, 3), Err(Error::Invalid));
}

#[test]
fn share_refuses_frames_that_are_not_the_roots() {
    let mut frames = frames();
    assert_eq!(frames.share(0x100, 3), Err(Error::Invalid));
    assert_eq!(frames.share(0x200, 3), Err(Error::Invalid));
    assert_eq!(frames.share(1 << 24, 3), Err(Error::Invalid));
    assert_eq!(frames.table().owner(0x100), Owner::Hv);
    assert_eq!(frames.table().owner(0x200), Owner::Reserved);
}
