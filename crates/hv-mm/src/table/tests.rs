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

#[test]
fn the_table_keeps_its_counts_of_hvs_frames_and_the_roots() {
    let counted = |table: &FrameTable| {
        assert_eq!(table.hv_count(), table.count(Owner::Hv, table.frames()));
        assert_eq!(table.root_count(), table.count(Owner::Root, table.frames()));
        (table.hv_count(), table.root_count())
    };
    let mut table = table();
    assert_eq!(counted(&table), (0x100, 0x100));
    // The boot steps: the root's RAM to hv, the root's RAM reserved, and MMIO to hv.
    table.carve(0x10, 2).unwrap();
    table.reserve(0x20, 3).unwrap();
    table.claim(0xf_ed90, 1).unwrap();
    assert_eq!(counted(&table), (0x103, 0xfb));
    // Run time: one of the root's frames shared and back, and another deposited.
    table.set(0x30, Owner::Shared { child: 1 });
    table.set(0x31, Owner::Pool { user: None });
    table.set(0x30, Owner::Root);
    assert_eq!(counted(&table), (0x103, 0xfa));
}
