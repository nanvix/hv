// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::region::{Region, RegionKind};

/// Frames with RAM at frames 0..0x100 and hv's memory at 0x100..0x200, and a pool that can hold
/// `capacity` frames.
fn frames(capacity: usize) -> Frames {
    let region = |start, pages, kind| Region { start, pages, kind };
    let regions = [
        region(0, 0x100, RegionKind::Ram),
        region(0x100, 0x100, RegionKind::Hv),
    ];
    Frames::new(FrameTable::new(&regions, 1 << 24), capacity)
}

#[test]
fn share_and_unshare_move_root_frames() {
    let mut frames = frames(0);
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
    let mut frames = frames(1);
    assert_eq!(frames.share(0x100, 3), Err(Error::Invalid));
    assert_eq!(frames.share(0x200, 3), Err(Error::Invalid));
    assert_eq!(frames.share(1 << 24, 3), Err(Error::Invalid));
    assert_eq!(frames.deposit(0x20), Ok(()));
    assert_eq!(frames.share(0x20, 3), Err(Error::Invalid));
    assert_eq!(frames.table().owner(0x100), Owner::Hv);
    assert_eq!(frames.table().owner(0x200), Owner::Reserved);
}

#[test]
fn the_pool_hands_out_deposited_frames() {
    let mut frames = frames(2);
    assert_eq!(frames.take(1), Err(Error::InsufficientMemory));
    assert_eq!(frames.deposit(0x10), Ok(()));
    assert_eq!(frames.deposit(0x11), Ok(()));
    assert_eq!(frames.take(1), Ok(0x11));
    assert_eq!(frames.table().owner(0x11), Owner::Pool { user: Some(1) });
    assert_eq!(frames.release(0x11, 2), Err(Error::Invalid));
    assert_eq!(frames.release(0x10, 1), Err(Error::Invalid));
    assert_eq!(frames.withdraw(), Ok(0x10));
    assert_eq!(frames.table().owner(0x10), Owner::Root);
    assert_eq!(frames.withdraw(), Err(Error::Invalid));
    assert_eq!(frames.release(0x11, 1), Ok(()));
    assert_eq!(frames.table().owner(0x11), Owner::Pool { user: None });
    assert_eq!(frames.withdraw(), Ok(0x11));
    assert_eq!(frames.withdraw(), Err(Error::Invalid));
}

#[test]
fn deposits_need_root_frames_and_room_in_the_pool() {
    let mut frames = frames(2);
    assert_eq!(frames.deposit(0x100), Err(Error::Invalid));
    assert_eq!(frames.deposit(1 << 24), Err(Error::Invalid));
    assert_eq!(frames.deposit(0x10), Ok(()));
    assert_eq!(frames.deposit(0x10), Err(Error::Invalid));
    assert_eq!(frames.take(1), Ok(0x10));
    assert_eq!(frames.deposit(0x11), Ok(()));
    assert_eq!(frames.deposit(0x12), Err(Error::InsufficientMemory));
    assert_eq!(frames.table().owner(0x12), Owner::Root);
    assert_eq!(frames.release(0x10, 1), Ok(()));
    assert_eq!(frames.deposit(0x12), Err(Error::InsufficientMemory));
    assert_eq!(frames.withdraw(), Ok(0x10));
    assert_eq!(frames.deposit(0x12), Ok(()));
    assert_eq!(frames.deposit(0x100), Err(Error::Invalid));
}
