// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_mm::table::Owner;

use super::*;
use crate::doubles::ports::Flush;
use crate::partition::tests::{Table, draining, table};
use crate::ports::{Rights, Timeout};

fn deposit(t: &mut Table, frame: u64) -> Result<(), Error> {
    t.deposit_memory(frame, Ghost::assume_new()).0
}

fn withdraw(t: &mut Table) -> Result<u64, Error> {
    t.withdraw_memory(Ghost::assume_new()).0
}

/// Whether the root's EPT and identity domain hide `frame`.
fn hidden(t: &Table, frame: u64) -> bool {
    let ept = t.root.ept.hidden.contains(&frame);
    assert_eq!(t.root.iommu.map.hidden.contains(&frame), ept);
    ept
}

#[test]
fn deposits_hide_frames_and_invalidate_the_root_once_the_reps_end() {
    let mut t = table(4, 0);
    assert_eq!(deposit(&mut t, 0x10), Ok(()));
    assert_eq!(deposit(&mut t, 0x11), Ok(()));
    for frame in [0x10, 0x11] {
        assert_eq!(t.frames.table().owner(frame), Owner::Pool { user: None });
        assert!(hidden(&t, frame));
    }
    assert!(t.cpus.flushes.is_empty());
    assert_eq!(t.root.iommu.drains, 0);
    assert_eq!(t.end_reps(), Ok(()));
    assert_eq!(
        t.cpus.flushes,
        [Flush::Invalidate {
            partition: 0,
            generation: 2
        }]
    );
    assert_eq!(t.root.iommu.drains, 1);
    assert_eq!(t.cpus.generations[&0], 2);
    assert_eq!(t.end_reps(), Ok(()));
    assert_eq!(t.root.iommu.drains, 1);
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(1));
    assert!([0x10, 0x11].contains(&t.child_at(1).space.root));
}

#[test]
fn deposits_refuse_frames_that_are_shared_or_not_the_roots_ram() {
    let mut t = table(4, 2);
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(1));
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
    assert_eq!(deposit(&mut t, 0x20), Err(Error::Invalid(Reason::InUse)));
    for frame in [0x80, 0x100, 0x1ff, 1 << 24, u64::MAX] {
        assert_eq!(deposit(&mut t, frame), Err(Error::Invalid(Reason::Access)));
    }
    assert_eq!(t.end_reps(), Ok(()));
    assert!(t.cpus.flushes.is_empty());
    assert_eq!(t.root.iommu.drains, 0);
}

#[test]
fn deposits_refuse_a_vps_run_page() {
    let mut t = table(4, 1);
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(1));
    // A VP whose run page is frames 0x30 and 0x31, as CreateVp registers it.
    t.vps.run_pages.insert((1, 0), [0x30, 0x31]);
    for frame in [0x30, 0x31] {
        assert_eq!(deposit(&mut t, frame), Err(Error::Invalid(Reason::InUse)));
        assert_eq!(t.frames.table().owner(frame), Owner::Root);
        assert!(!hidden(&t, frame));
    }
    assert_eq!(deposit(&mut t, 0x32), Ok(()));
}

#[test]
fn a_deposit_that_needs_memory_changes_nothing() {
    let mut t = table(4, 0);
    t.root.ept.full.set(true);
    assert_eq!(deposit(&mut t, 0x10), Err(Error::InsufficientMemory));
    t.root.ept.full.set(false);
    t.root.iommu.map.full.set(true);
    assert_eq!(deposit(&mut t, 0x10), Err(Error::InsufficientMemory));
    assert!(!hidden(&t, 0x10));
    assert_eq!(t.frames.table().owner(0x10), Owner::Root);
    let mut t = table(4, 16);
    assert_eq!(deposit(&mut t, 0x10), Err(Error::InsufficientMemory));
    assert!(!hidden(&t, 0x10));
    assert_eq!(t.frames.table().owner(0x10), Owner::Root);
    assert_eq!(t.end_reps(), Ok(()));
    assert!(t.cpus.flushes.is_empty());
    assert_eq!(t.root.iommu.drains, 0);
}

#[test]
fn a_drain_that_times_out_fails_the_end_of_the_reps() {
    let mut t = table(4, 0);
    t.root.iommu.stuck.set(true);
    assert_eq!(deposit(&mut t, 0x10), Ok(()));
    assert_eq!(t.end_reps(), Err(Timeout));
}

#[test]
fn withdrawals_return_free_pool_frames_to_the_root_until_none_is_left() {
    let mut t = table(4, 2);
    let mut frames = [withdraw(&mut t).unwrap(), withdraw(&mut t).unwrap()];
    frames.sort();
    assert_eq!(frames, [0x80, 0x81]);
    for frame in frames {
        assert_eq!(t.frames.table().owner(frame), Owner::Root);
        assert!(!t.root.ept.hidden.contains(&frame));
        assert!(!t.root.iommu.map.hidden.contains(&frame));
    }
    assert_eq!(withdraw(&mut t), Err(Error::Invalid(Reason::NoResources)));
    assert_eq!(t.end_reps(), Ok(()));
    assert!(t.cpus.flushes.is_empty());
    assert_eq!(t.root.iommu.drains, 0);
}

#[test]
fn withdrawals_leave_the_pool_frames_that_hold_metadata() {
    let mut t = table(4, 2);
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(1));
    let root = t.child_at(1).space.root;
    let frame = withdraw(&mut t).unwrap();
    assert_ne!(frame, root);
    assert_eq!(withdraw(&mut t), Err(Error::Invalid(Reason::NoResources)));
    assert_eq!(t.frames.table().owner(root), Owner::Pool { user: Some(1) });
    assert!(t.root.ept.hidden.contains(&root));
    assert!(t.root.iommu.map.hidden.contains(&root));
}

#[test]
fn reveals_on_iommus_whose_reveals_drain_drain_once_the_reps_end() {
    // An AMD IOMMU may hold the walk that faulted on a hidden frame, so the reps that reveal
    // frames leave one drain for the end of the execution: withdrawals,
    let mut t = draining(4, 2);
    assert!(t.withdraw_memory(Ghost::assume_new()).0.is_ok());
    assert!(t.withdraw_memory(Ghost::assume_new()).0.is_ok());
    assert_eq!(t.root.iommu.drains, 0);
    assert_eq!(t.end_reps(), Ok(()));
    assert_eq!(t.root.iommu.drains, 1);
    assert!(t.cpus.flushes.is_empty());
    assert_eq!(t.end_reps(), Ok(()));
    assert_eq!(t.root.iommu.drains, 1);
    // and a deposit that undoes its hide, which a full pool refuses, but not one whose hide
    // failed, which revealed nothing.
    let mut t = draining(4, 16);
    assert_eq!(
        t.deposit_memory(0x10, Ghost::assume_new()).0,
        Err(Error::InsufficientMemory)
    );
    assert_eq!(t.end_reps(), Ok(()));
    assert_eq!(t.root.iommu.drains, 1);
    t.root.iommu.map.full.set(true);
    assert_eq!(
        t.deposit_memory(0x10, Ghost::assume_new()).0,
        Err(Error::InsufficientMemory)
    );
    assert_eq!(t.end_reps(), Ok(()));
    assert_eq!(t.root.iommu.drains, 1);
    // A drain that times out fails the end of the reps.
    let mut t = draining(4, 1);
    t.root.iommu.stuck.set(true);
    assert!(t.withdraw_memory(Ghost::assume_new()).0.is_ok());
    assert_eq!(t.end_reps(), Err(Timeout));
}
