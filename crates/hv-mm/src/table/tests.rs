// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::region::{Region, RegionKind};

const LIMIT: u64 = 1 << 24;

/// A table with RAM at frames 0..0x100 and hv's memory at 0x100..0x200.
fn table() -> FrameTable {
    let region = |start, pages, kind| Region { start, pages, kind };
    let regions = [
        region(0, 0x100, RegionKind::Ram),
        region(0x100, 0x100, RegionKind::Hv),
    ];
    FrameTable::new(&regions, LIMIT)
}

#[test]
fn has_compares_owners() {
    let table = table();
    let owners = [
        Owner::Hv,
        Owner::Pool { user: None },
        Owner::Pool { user: Some(0) },
        Owner::Root,
        Owner::Shared { child: 1 },
        Owner::Reserved,
    ];
    for frame in [0xff, 0x100, LIMIT - 1] {
        for owner in owners {
            assert_eq!(table.has(frame, owner), table.owner(frame) == owner);
        }
    }
    assert!(table.has(0xff, Owner::Root));
    assert!(!table.has(LIMIT, Owner::Reserved));
}
