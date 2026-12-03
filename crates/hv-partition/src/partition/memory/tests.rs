// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_mm::table::Owner;

use super::*;
use crate::partition::tests::Table;
use crate::ports::mock::Flush;

const RW: Rights = Rights {
    read: true,
    write: true,
    execute: false,
};

/// A table with two children, over RAM at frames 0..0x100 and hv's memory at 0x100..0x200, whose
/// pool holds the root's deposits of frames 0x80..0x88.
fn table() -> Table {
    let mut t = crate::partition::tests::table(4, 8);
    assert_eq!(t.create_partition(Ghost::assume_new()).0, Ok(1));
    assert_eq!(t.create_partition(Ghost::assume_new()).0, Ok(2));
    t
}

fn map_rw(t: &mut Table, p: u64, gfn: u64, frame: u64) -> Result<(), Error> {
    t.map_gpa(p, gfn, frame, RW, Ghost::assume_new()).0
}

/// Maps guest frame `gfn` of child `p` to root frame `frame`.
fn map(t: &mut Table, p: u64, gfn: u64, frame: u64) {
    assert_eq!(map_rw(t, p, gfn, frame), Ok(()));
}

fn protect(t: &mut Table, p: u64, gfn: u64, rights: Rights) -> Result<(), Error> {
    t.protect_gpa(p, gfn, rights, Ghost::assume_new()).0
}

fn unmap(t: &mut Table, p: u64, gfn: u64) -> Result<(), Error> {
    t.unmap_gpa(p, gfn, Ghost::assume_new()).0
}

const RX: Rights = Rights {
    read: true,
    write: false,
    execute: true,
};

#[test]
fn protecting_changes_the_rights_and_invalidates_once_the_reps_end() {
    let mut t = table();
    map(&mut t, 1, 0x10, 0x20);
    map(&mut t, 1, 0x11, 0x21);
    assert_eq!(protect(&mut t, 1, 0x10, RX), Ok(()));
    assert_eq!(protect(&mut t, 1, 0x11, RX), Ok(()));
    assert!(t.cpus.flushes.is_empty());
    assert_eq!(t.end_reps(), Ok(()));
    assert_eq!(
        t.cpus.flushes,
        [Flush::Invalidate {
            partition: 1,
            generation: 4
        }]
    );
    assert_eq!(t.cpus.generations[&1], 4);
    assert_eq!(t.child_at(1).space.lookup(0x10), Some((0x20, RX)));
    assert_eq!(t.end_reps(), Ok(()));
    assert_eq!(t.cpus.flushes.len(), 1);
}

#[test]
fn reps_on_another_partition_carry_out_the_pending_invalidation_first() {
    let mut t = table();
    map(&mut t, 1, 0x10, 0x20);
    map(&mut t, 2, 0x10, 0x21);
    assert_eq!(protect(&mut t, 1, 0x10, RX), Ok(()));
    assert_eq!(protect(&mut t, 2, 0x10, RX), Ok(()));
    assert_eq!(t.end_reps(), Ok(()));
    assert_eq!(
        t.cpus.flushes,
        [
            Flush::Invalidate {
                partition: 1,
                generation: 3
            },
            Flush::Invalidate {
                partition: 2,
                generation: 4
            }
        ]
    );
}

#[test]
fn protecting_refuses_unmapped_pages_and_rights_without_read() {
    let mut t = table();
    map(&mut t, 1, 0x10, 0x20);
    let write = Rights {
        read: false,
        write: true,
        execute: false,
    };
    assert_eq!(
        protect(&mut t, 1, 0x11, RW),
        Err(Error::Invalid(Reason::Parameter))
    );
    assert_eq!(
        protect(&mut t, 1, 0x10, write),
        Err(Error::Invalid(Reason::Parameter))
    );
    for p in [0, 3, 4, u64::MAX] {
        assert_eq!(
            protect(&mut t, p, 0x10, RW),
            Err(Error::Invalid(Reason::Partition))
        );
    }
    assert_eq!(t.end_reps(), Ok(()));
    assert!(t.cpus.flushes.is_empty());
    assert_eq!(t.cpus.last, 2);
}

#[test]
fn unmapping_returns_frames_and_tables_and_invalidates_once_the_reps_end() {
    let mut t = table();
    map(&mut t, 1, 0x1000, 0x20);
    map(&mut t, 1, 0x1001, 0x21);
    let tables = t.child_at(1).space.tables[&8];
    assert_eq!(unmap(&mut t, 1, 0x1000), Ok(()));
    assert_eq!(unmap(&mut t, 1, 0x1001), Ok(()));
    assert!(t.cpus.flushes.is_empty());
    assert_eq!(t.end_reps(), Ok(()));
    assert_eq!(
        t.cpus.flushes,
        [Flush::Invalidate {
            partition: 1,
            generation: 4
        }]
    );
    assert_eq!(t.cpus.generations[&1], 4);
    for frame in [0x20, 0x21] {
        assert_eq!(t.frames.table().owner(frame), Owner::Root);
    }
    assert_eq!(t.frames.table().owner(tables), Owner::Pool { user: None });
    assert!(t.child_at(1).space.is_empty());
}

#[test]
fn unmapping_skips_guest_frames_that_are_not_mapped() {
    let mut t = table();
    assert_eq!(unmap(&mut t, 1, 0x1000), Ok(()));
    for p in [0, 3, 4, u64::MAX] {
        assert_eq!(unmap(&mut t, p, 0), Err(Error::Invalid(Reason::Partition)));
    }
    assert_eq!(t.end_reps(), Ok(()));
    assert!(t.cpus.flushes.is_empty());
    assert_eq!(t.cpus.last, 2);
}

#[test]
fn unmapping_and_protecting_refuse_pages_inside_a_large_mapping() {
    let mut t = table();
    let space = &mut t.children[1].as_mut().unwrap().space;
    assert_eq!(space.map_large(&mut t.frames, 1, 0x200, 0, RW), Ok(()));
    let bad = Err(Error::Invalid(Reason::Parameter));
    for gfn in [0x200, 0x2ff, 0x3ff] {
        assert_eq!(unmap(&mut t, 1, gfn), bad);
        assert_eq!(protect(&mut t, 1, gfn, RX), bad);
        assert_eq!(t.query_gpa(1, gfn), Ok(Some((gfn - 0x200, RW))));
    }
    assert_eq!(unmap(&mut t, 1, 0x400), Ok(()));
    assert_eq!(t.end_reps(), Ok(()));
    assert!(t.cpus.flushes.is_empty());
}

#[test]
fn queries_see_the_roots_identity_map_and_the_childrens_mappings() {
    let mut t = table();
    map(&mut t, 1, 0x10, 0x20);
    let all = Rights {
        read: true,
        write: true,
        execute: true,
    };
    assert_eq!(t.query_gpa(0, 0x30), Ok(Some((0x30, all))));
    assert_eq!(t.query_gpa(0, 0x20), Ok(Some((0x20, all))));
    assert_eq!(t.query_gpa(0, 0x200), Ok(Some((0x200, all))));
    assert_eq!(t.query_gpa(0, 0x80), Ok(None));
    assert_eq!(t.query_gpa(0, 0x100), Ok(None));
    assert_eq!(t.query_gpa(0, 1 << 24), Ok(None));
    assert_eq!(t.query_gpa(1, 0x10), Ok(Some((0x20, RW))));
    assert_eq!(t.query_gpa(1, 0x11), Ok(None));
    for p in [3, 4, u64::MAX] {
        assert_eq!(t.query_gpa(p, 0), Err(Error::Invalid(Reason::Partition)));
    }
}

#[test]
fn root_ram_is_the_roots_frames_and_the_shared_ones() {
    let mut t = table();
    map(&mut t, 1, 0x10, 0x20);
    assert!(t.root_ram(0x30));
    assert!(t.root_ram(0x20));
    for frame in [0x80, 0x100, 0x200, 1 << 24, u64::MAX] {
        assert!(!t.root_ram(frame));
    }
}

#[test]
fn mapping_shares_the_frame_with_the_child_and_takes_tables_from_the_pool() {
    let mut t = table();
    map(&mut t, 1, 0x10, 0x20);
    assert_eq!(t.frames.table().owner(0x20), Owner::Shared { child: 1 });
    let table = t.child_at(1).space.tables[&0];
    assert_eq!(t.frames.table().owner(table), Owner::Pool { user: Some(1) });
    assert_eq!(t.query_gpa(1, 0x10), Ok(Some((0x20, RW))));
    assert_eq!(t.end_reps(), Ok(()));
    assert!(t.cpus.flushes.is_empty());
}

#[test]
fn mapping_needs_pool_frames_for_its_tables() {
    let mut t = table();
    for gfn in 0..6 {
        map(&mut t, 1, gfn << 9, 0x20 + gfn);
    }
    assert_eq!(
        map_rw(&mut t, 1, 6 << 9, 0x26),
        Err(Error::InsufficientMemory)
    );
    assert_eq!(t.frames.table().owner(0x26), Owner::Root);
    assert_eq!(t.query_gpa(1, 6 << 9), Ok(None));
    assert_eq!(unmap(&mut t, 1, 0), Ok(()));
    assert_eq!(t.end_reps(), Ok(()));
    assert_eq!(map_rw(&mut t, 1, 6 << 9, 0x26), Ok(()));
}

#[test]
fn a_root_frame_maps_into_one_child_at_one_guest_frame() {
    let mut t = table();
    map(&mut t, 1, 0x10, 0x20);
    let in_use = Err(Error::Invalid(Reason::InUse));
    assert_eq!(map_rw(&mut t, 1, 0x10, 0x21), in_use);
    assert_eq!(map_rw(&mut t, 1, 0x11, 0x20), in_use);
    assert_eq!(map_rw(&mut t, 2, 0x10, 0x20), in_use);
    assert_eq!(t.query_gpa(1, 0x11), Ok(None));
    assert_eq!(t.query_gpa(2, 0x10), Ok(None));
}

#[test]
fn mapping_refuses_frames_that_are_not_the_roots_ram() {
    let mut t = table();
    let denied = Err(Error::Invalid(Reason::Access));
    for frame in [0x80, 0x100, 0x1ff, 0x200, 1 << 24, u64::MAX] {
        assert_eq!(map_rw(&mut t, 1, 0x10, frame), denied);
    }
    assert_eq!(t.query_gpa(1, 0x10), Ok(None));
}

#[test]
fn mapping_refuses_bad_rights_guest_frames_and_partitions() {
    let mut t = table();
    let execute_only = Rights {
        read: false,
        write: false,
        execute: true,
    };
    let bad = Err(Error::Invalid(Reason::Parameter));
    assert_eq!(
        t.map_gpa(1, 0x10, 0x20, execute_only, Ghost::assume_new())
            .0,
        bad
    );
    assert_eq!(map_rw(&mut t, 1, MAX_GFN, 0x20), bad);
    for p in [0, 3, u64::MAX] {
        assert_eq!(
            map_rw(&mut t, p, 0x10, 0x20),
            Err(Error::Invalid(Reason::Partition))
        );
    }
    assert_eq!(t.frames.table().owner(0x20), Owner::Root);
}
