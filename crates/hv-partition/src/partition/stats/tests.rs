// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_mm::table::Owner;

use super::*;
use crate::partition::tests::{Table, table};
use crate::ports::Rights;

const RW: Rights = Rights {
    read: true,
    write: true,
    execute: false,
};

/// The pool frames that hold child `p`'s metadata, as the frame table records them.
fn metadata(t: &Table, p: u16) -> u64 {
    (0..0x800)
        .filter(|&f| t.frames.table().owner(f) == Owner::Pool { user: Some(p) })
        .count() as u64
}

/// Checks child `p`'s counts: `mapped_pages`, and the frame table's pool frames for it.
fn counts_of(t: &Table, p: u64, mapped_pages: u64) {
    assert_eq!(
        t.partition_counts(p),
        Some(PartitionCounts {
            vps: 0,
            mapped_pages,
            pool_frames: metadata(t, p as u16),
            empty_destinations: 0,
        })
    );
}

#[test]
fn counts_follow_the_children_and_the_pool() {
    let mut t = table(4, 8);
    let empty = Counts {
        partitions: 0,
        pool_frames: 8,
        pool_free: 8,
    };
    assert_eq!(t.counts(), empty);
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(1));
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(2));
    assert_eq!(
        t.counts(),
        Counts {
            partitions: 2,
            pool_frames: 8,
            pool_free: 6,
        }
    );
    assert_eq!(t.delete_partition(1, Ghost::assume_new()).0, Ok(()));
    assert_eq!(t.delete_partition(2, Ghost::assume_new()).0, Ok(()));
    assert_eq!(t.counts(), empty);
}

#[test]
fn a_childs_counts_follow_its_mappings_and_tables() {
    let mut t = table(4, 8);
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(1));
    counts_of(&t, 1, 0);
    let map = |t: &mut Table, gfn, frame, large| {
        t.map_gpa(1, gfn, frame, RW, large, Ghost::assume_new()).0
    };
    let unmap = |t: &mut Table, gfn, large| t.unmap_gpa(1, gfn, large, Ghost::assume_new()).0;
    assert_eq!(map(&mut t, 0x10, 0x20, false), Ok(()));
    assert_eq!(map(&mut t, 0x11, 0x21, false), Ok(()));
    counts_of(&t, 1, 2);
    assert_eq!(map(&mut t, 0x200, 0x400, true), Ok(()));
    counts_of(&t, 1, 514);
    assert_eq!(unmap(&mut t, 0x10, false), Ok(()));
    counts_of(&t, 1, 513);
    assert_eq!(unmap(&mut t, 0x200, true), Ok(()));
    counts_of(&t, 1, 1);
    // A large unmap over 4 KiB mappings counts each page that it unmaps.
    assert_eq!(unmap(&mut t, 0, true), Ok(()));
    counts_of(&t, 1, 0);
    assert_eq!(t.end_reps(), Ok(()));
}

#[test]
fn only_children_have_counts() {
    let mut t = table(4, 8);
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(1));
    for p in [0, 2, 3, 4, 1 << 16] {
        assert_eq!(t.partition_counts(p), None);
    }
}

#[test]
fn a_childs_counts_include_its_vps_and_their_records() {
    let mut t = table(4, 8);
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(1));
    for (index, run_page) in [(0, [0x30, 0x31]), (5, [0x32, 0x33])] {
        let r = t.create_vp(1, index, run_page, Ghost::assume_new()).0;
        assert_eq!(r, Ok(()));
    }
    // The EPT's root table, and three frames for each VP's record.
    assert_eq!(metadata(&t, 1), 7);
    assert_eq!(
        t.partition_counts(1),
        Some(PartitionCounts {
            vps: 2,
            mapped_pages: 0,
            pool_frames: 7,
            empty_destinations: 0,
        })
    );
}

#[test]
fn only_a_childs_vps_have_counters() {
    let mut t = table(4, 8);
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(1));
    let r = t.create_vp(1, 3, [0x30, 0x31], Ghost::assume_new()).0;
    assert_eq!(r, Ok(()));
    // The double counts a VP's index as its dispatches.
    let counters = VpStats {
        dispatches: 3,
        ..VpStats::default()
    };
    assert_eq!(t.vp_counts(1, 3, Ghost::assume_new()), Ok(counters));
    for p in [0, 2, u64::MAX] {
        assert_eq!(
            t.vp_counts(p, 3, Ghost::assume_new()),
            Err(Error::Invalid(Reason::Partition))
        );
    }
    for vp in [0, 4, u32::MAX] {
        assert_eq!(
            t.vp_counts(1, vp, Ghost::assume_new()),
            Err(Error::Invalid(Reason::VpIndex))
        );
    }
}

/// The census of the frame table, counted frame by frame from each frame's owner.
fn owners(t: &Table) -> Census {
    let table = t.frames.table();
    let mut census = Census {
        frames: table.frames(),
        hv: 0,
        root: 0,
        shared: 0,
        pool_free: 0,
        pool_used: 0,
        reserved: 0,
    };
    for f in 0..table.frames() {
        match table.owner(f) {
            Owner::Hv => census.hv += 1,
            Owner::Root => census.root += 1,
            Owner::Shared { .. } => census.shared += 1,
            Owner::Pool { user: None } => census.pool_free += 1,
            Owner::Pool { user: Some(_) } => census.pool_used += 1,
            Owner::Reserved => census.reserved += 1,
        }
    }
    census
}

#[test]
fn the_census_counts_each_frames_owner() {
    let mut t = table(4, 8);
    assert_eq!(t.census(), owners(&t));
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(1));
    let map = t.map_gpa(1, 0x10, 0x20, RW, false, Ghost::assume_new()).0;
    assert_eq!(map, Ok(()));
    let census = t.census();
    assert_eq!(census, owners(&t));
    assert_eq!(census.shared, 1);
    assert!(census.pool_used >= 1);
    assert_eq!(t.end_reps(), Ok(()));
}
