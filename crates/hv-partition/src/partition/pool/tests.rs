// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_mm::table::Owner;

use super::*;
use crate::partition::tests::{Table, table};

fn withdraw(t: &mut Table) -> Result<u64, Error> {
    t.withdraw_memory(Ghost::assume_new()).0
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
    assert!(t.cpus.flushes.is_empty());
    assert_eq!(t.root.iommu.drains, 0);
}

#[test]
fn withdrawals_leave_the_pool_frames_that_hold_metadata() {
    let mut t = table(4, 2);
    assert_eq!(t.create_partition(Ghost::assume_new()).0, Ok(1));
    let root = t.child_at(1).space.root;
    let frame = withdraw(&mut t).unwrap();
    assert_ne!(frame, root);
    assert_eq!(withdraw(&mut t), Err(Error::Invalid(Reason::NoResources)));
    assert_eq!(t.frames.table().owner(root), Owner::Pool { user: Some(1) });
    assert!(t.root.ept.hidden.contains(&root));
    assert!(t.root.iommu.map.hidden.contains(&root));
}
