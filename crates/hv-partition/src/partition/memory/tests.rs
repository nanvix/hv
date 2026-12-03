// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_mm::region::{Region, RegionKind};
use hv_mm::table::{FrameTable, Owner};

use super::*;
use crate::ports::mock::{Cpus, Flush, Space, ram};

type Table = Partitions<Space, Cpus>;

const RW: Rights = Rights {
    read: true,
    write: true,
    execute: false,
};

/// A table with two children, over RAM at frames 0..0x100 and hv's memory at 0x100..0x200, whose
/// pool holds the root's deposits of frames 0x80..0x88.
fn table() -> Table {
    let region = |start, pages, kind| Region { start, pages, kind };
    let regions = [
        region(0, 0x100, RegionKind::Ram),
        region(0x100, 0x100, RegionKind::Hv),
    ];
    let mut frames = Frames::new(FrameTable::new(&regions, 1 << 24), 16, ram());
    for frame in 0x80..0x88 {
        assert_eq!(frames.deposit(frame), Ok(()));
    }
    let mut t = Partitions::new(frames, 4, Cpus::default());
    assert_eq!(t.create_partition(Ghost::assume_new()).0, Ok(1));
    assert_eq!(t.create_partition(Ghost::assume_new()).0, Ok(2));
    t
}

/// Maps guest frame `gfn` of child `p` to root frame `frame`, as MapGpaPages does.
fn map(t: &mut Table, p: u16, gfn: u64, frame: u64) {
    assert_eq!(t.frames.share(frame, p), Ok(()));
    let child = t.children[p as usize].as_mut().unwrap();
    assert_eq!(child.space.map(&mut t.frames, p, gfn, frame, RW), Ok(()));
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
    t.end_reps();
    assert_eq!(
        t.cpus.flushes,
        [Flush::Invalidate {
            partition: 1,
            generation: 4
        }]
    );
    assert_eq!(t.child_at(1).generation, 4);
    assert_eq!(t.child_at(1).space.lookup(0x10), Some((0x20, RX)));
    t.end_reps();
    assert_eq!(t.cpus.flushes.len(), 1);
}

#[test]
fn reps_on_another_partition_carry_out_the_pending_invalidation_first() {
    let mut t = table();
    map(&mut t, 1, 0x10, 0x20);
    map(&mut t, 2, 0x10, 0x21);
    assert_eq!(protect(&mut t, 1, 0x10, RX), Ok(()));
    assert_eq!(protect(&mut t, 2, 0x10, RX), Ok(()));
    t.end_reps();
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
    t.end_reps();
    assert!(t.cpus.flushes.is_empty());
    assert_eq!(t.generation, 2);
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
    t.end_reps();
    assert_eq!(
        t.cpus.flushes,
        [Flush::Invalidate {
            partition: 1,
            generation: 4
        }]
    );
    assert_eq!(t.child_at(1).generation, 4);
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
    t.end_reps();
    assert!(t.cpus.flushes.is_empty());
    assert_eq!(t.generation, 2);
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
