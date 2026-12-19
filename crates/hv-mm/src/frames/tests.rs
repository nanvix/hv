// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::region::{Region, RegionKind};

extern crate std;
use std::alloc::{Layout, alloc};

/// RAM for frames 0..0x100: a buffer that the tests never free, at the address it returns. Its
/// bytes start out as 0xa5, so that zeroing shows.
fn ram() -> u64 {
    let layout = Layout::from_size_align(0x10_0000, 0x1000).unwrap();
    // SAFETY: the layout has a nonzero size.
    let base = unsafe { alloc(layout) };
    assert!(!base.is_null());
    // SAFETY: the buffer holds the layout's size in bytes.
    unsafe { base.write_bytes(0xa5, layout.size()) };
    base as u64
}

/// Frames with RAM at frames 0..0x100, in the buffer at `ram`, and hv's memory at 0x100..0x200,
/// and a pool that can hold `capacity` frames.
fn frames_in(ram: u64, capacity: usize) -> Frames {
    let region = |start, pages, kind| Region { start, pages, kind };
    let regions = [
        region(0, 0x100, RegionKind::Ram),
        region(0x100, 0x100, RegionKind::Hv),
    ];
    // SAFETY: the pool zeroes only RAM frames, which the buffer holds at their address plus
    // `ram`, and nothing else uses a frame while the pool zeroes it.
    let memory = unsafe { DirectMem::new(ram) };
    Frames::new(FrameTable::new(&regions, 1 << 24), capacity, memory)
}

fn frames(capacity: usize) -> Frames {
    frames_in(ram(), capacity)
}

/// Whether frame `frame` of the RAM at `ram` holds only zeros.
fn zeroed(ram: u64, frame: u64) -> bool {
    (0..512).all(|index| {
        // SAFETY: the buffer at `ram` holds the frame, which the pool isn't writing now.
        unsafe { ((ram + frame * 0x1000 + index * 8) as *const u64).read_volatile() == 0 }
    })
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

#[test]
fn the_pool_zeroes_what_it_frees_and_what_the_root_withdraws() {
    let ram = ram();
    let mut frames = frames_in(ram, 3);
    for frame in [0x10, 0x11, 0x12] {
        assert_eq!(frames.deposit(frame), Ok(()));
    }
    assert_eq!(frames.take(1), Ok(0x12));
    assert_eq!(frames.release(0x12, 2), Err(Error::Invalid));
    assert!(!zeroed(ram, 0x12));
    assert_eq!(frames.release(0x12, 1), Ok(()));
    assert!(zeroed(ram, 0x12));
    assert!(!zeroed(ram, 0x11) && !zeroed(ram, 0x13));
    assert_eq!(frames.withdraw(), Ok(0x12));
    assert_eq!(frames.withdraw(), Ok(0x11));
    assert!(zeroed(ram, 0x11));
    assert!(!zeroed(ram, 0x10));
}

#[test]
fn the_census_follows_each_change_and_adds_up() {
    let mut frames = frames(2);
    let start = Census {
        frames: 1 << 24,
        hv: 0x100,
        root: 0x100,
        shared: 0,
        pool_free: 0,
        pool_used: 0,
        reserved: (1 << 24) - 0x200,
    };
    assert_eq!(frames.census(), start);
    assert_eq!(frames.deposit(0x10), Ok(()));
    assert_eq!(frames.deposit(0x11), Ok(()));
    assert_eq!(frames.take(1), Ok(0x11));
    assert_eq!(frames.share(0x20, 3), Ok(()));
    assert_eq!(frames.share(0x100, 3), Err(Error::Invalid));
    let census = frames.census();
    assert_eq!(
        census,
        Census {
            root: 0xfd,
            shared: 1,
            pool_free: 1,
            pool_used: 1,
            ..start
        }
    );
    let classes = [
        census.hv,
        census.root,
        census.shared,
        census.pool_free,
        census.pool_used,
        census.reserved,
    ];
    assert_eq!(classes.iter().sum::<u64>(), census.frames);
    assert_eq!(frames.unshare(0x20, 3), Ok(()));
    assert_eq!(frames.release(0x11, 1), Ok(()));
    assert_eq!(frames.withdraw(), Ok(0x11));
    assert_eq!(frames.withdraw(), Ok(0x10));
    assert_eq!(frames.census(), start);
}

#[test]
fn the_pool_holds_the_deposit_limit_up_to_the_roots_ram_or_a_64th_of_it() {
    let size = |capacity, bytes| PoolSize { capacity, bytes };
    // 4 GiB of the root's RAM.
    assert_eq!(pool_size(0x10_0000, 0), size(0x4000, 0x2_0007));
    assert_eq!(pool_size(0x10_0000, 16 << 20), size(0x1000, 0x8007));
    assert_eq!(pool_size(0x10_0000, 0x1fff), size(1, 15));
    assert_eq!(pool_size(0x100, 1 << 40), size(0x100, 0x807));
    assert_eq!(pool_size(0x3f, 0), size(0, 7));
    assert_eq!(
        pool_size(u64::MAX, 0),
        size(0x3ff_ffff_ffff_ffff, 0x1fff_ffff_ffff_ffff)
    );
}
