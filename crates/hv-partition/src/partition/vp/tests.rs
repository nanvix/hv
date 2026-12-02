// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_mm::table::Owner;

use super::*;
use crate::partition::tests::{Table, table};
use crate::ports::Rights;
use crate::ports::vps::mock::Record;

fn create_vp(t: &mut Table, p: u64, index: u32, run_page: [u64; 2]) -> Result<(), Error> {
    t.create_vp(p, index, run_page, Ghost::assume_new()).0
}

/// A table with child 1 in setup, whose pool has `pool` frames left.
fn child(pool: u64) -> Table {
    let mut t = table(4, pool + 1);
    assert_eq!(t.create_partition(Ghost::assume_new()).0, Ok(1));
    t
}

#[test]
fn a_vp_starts_with_its_run_page_its_childs_ept_root_and_three_pool_frames() {
    let mut t = child(3);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    assert_eq!(t.vps.run_pages[&(1, 0)], [0x30, 0x31]);
    let Record { frames, ept } = t.vps.records[&(1, 0)].clone();
    assert_eq!(ept, t.ept(1).unwrap());
    assert_eq!(frames.len(), 3);
    for frame in frames {
        assert_eq!(t.frames.table().owner(frame), Owner::Pool { user: Some(1) });
    }
    for frame in [0x30, 0x31] {
        assert_eq!(t.frames.table().owner(frame), Owner::Root);
    }
}

#[test]
fn a_vp_that_finds_no_pool_frames_changes_nothing() {
    let mut t = child(2);
    let root = t.child_at(1).space.root;
    assert_eq!(
        create_vp(&mut t, 1, 0, [0x30, 0x31]),
        Err(Error::InsufficientMemory)
    );
    assert!(!t.vps.exists(1, 0));
    assert!(t.vps.records.is_empty());
    for frame in [0x80, 0x81, 0x82] {
        let owner = if frame == root {
            Owner::Pool { user: Some(1) }
        } else {
            Owner::Pool { user: None }
        };
        assert_eq!(t.frames.table().owner(frame), owner);
    }
}

#[test]
fn creation_refuses_missing_or_finalized_children_and_indices_out_of_range() {
    let mut t = child(6);
    assert_eq!(t.create_partition(Ghost::assume_new()).0, Ok(2));
    assert_eq!(t.finalize_partition(2, Ghost::assume_new()).0, Ok(()));
    for p in [0, 3, u64::MAX] {
        assert_eq!(
            create_vp(&mut t, p, 0, [0x30, 0x31]),
            Err(Error::Invalid(Reason::Partition))
        );
    }
    assert_eq!(
        create_vp(&mut t, 2, 0, [0x30, 0x31]),
        Err(Error::Invalid(Reason::State))
    );
    for index in [MAX_VPS, u32::MAX] {
        assert_eq!(
            create_vp(&mut t, 1, index, [0x30, 0x31]),
            Err(Error::Invalid(Reason::VpIndex))
        );
    }
    assert_eq!(create_vp(&mut t, 1, MAX_VPS - 1, [0x30, 0x31]), Ok(()));
}

#[test]
fn creation_refuses_an_existing_vp_and_run_pages_in_use_or_outside_the_roots_ram() {
    let mut t = child(4);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    assert_eq!(
        create_vp(&mut t, 1, 0, [0x40, 0x41]),
        Err(Error::Invalid(Reason::InUse))
    );
    // Frame 0x20 is shared with the child once a guest page maps it.
    let rights = Rights {
        read: true,
        write: true,
        execute: false,
    };
    assert_eq!(
        t.map_gpa(1, 0, 0x20, rights, false, Ghost::assume_new()).0,
        Ok(())
    );
    assert_eq!(t.end_reps(), Ok(()));
    for run_page in [[0x20, 0x41], [0x40, 0x31], [0x30, 0x41]] {
        assert_eq!(
            create_vp(&mut t, 1, 1, run_page),
            Err(Error::Invalid(Reason::InUse))
        );
    }
    // Pool frames, hv's memory, and frames past the table aren't the root's RAM.
    for run_page in [
        [0x81, 0x41],
        [0x40, 0x100],
        [0x40, 1 << 24],
        [u64::MAX, 0x41],
    ] {
        assert_eq!(
            create_vp(&mut t, 1, 1, run_page),
            Err(Error::Invalid(Reason::Access))
        );
    }
    assert!(!t.vps.exists(1, 1));
}

#[test]
fn delete_partition_refuses_a_child_with_a_vp() {
    let mut t = child(3);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    assert_eq!(
        t.delete_partition(1, Ghost::assume_new()).0,
        Err(Error::Invalid(Reason::InUse))
    );
}

fn delete_vp(t: &mut Table, p: u64, index: u32) -> Result<(), Error> {
    t.delete_vp(p, index, Ghost::assume_new()).0
}

#[test]
fn deleting_a_vp_returns_its_records_and_frees_its_run_page() {
    let mut t = child(3);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    let records = t.vps.records[&(1, 0)].frames.clone();
    assert_eq!(delete_vp(&mut t, 1, 0), Ok(()));
    assert!(!t.vps.exists(1, 0));
    for frame in records {
        assert_eq!(t.frames.table().owner(frame), Owner::Pool { user: None });
    }
    // The run page and the pool frames can serve a new VP, and the child can go.
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    assert_eq!(delete_vp(&mut t, 1, 0), Ok(()));
    assert_eq!(t.delete_partition(1, Ghost::assume_new()).0, Ok(()));
}

#[test]
fn deletion_refuses_missing_children_and_vps_and_a_vp_that_runs() {
    let mut t = child(3);
    assert_eq!(create_vp(&mut t, 1, 0, [0x30, 0x31]), Ok(()));
    for p in [0, 2, u64::MAX] {
        assert_eq!(
            delete_vp(&mut t, p, 0),
            Err(Error::Invalid(Reason::Partition))
        );
    }
    for index in [1, MAX_VPS, u32::MAX] {
        assert_eq!(
            delete_vp(&mut t, 1, index),
            Err(Error::Invalid(Reason::VpIndex))
        );
    }
    assert_eq!(t.finalize_partition(1, Ghost::assume_new()).0, Ok(()));
    // A dispatch runs the VP on CPU 3.
    t.vps.running.insert((1, 0), 3);
    assert_eq!(
        delete_vp(&mut t, 1, 0),
        Err(Error::Invalid(Reason::VpState))
    );
    assert!(t.vps.exists(1, 0));
    t.vps.running.clear();
    assert_eq!(delete_vp(&mut t, 1, 0), Ok(()));
}
