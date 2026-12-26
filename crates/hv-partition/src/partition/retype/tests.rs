// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::doubles::ports::Flush;
use crate::partition::tests::{Table, table};

/// A table with one child, whose root has MTRR values 0 and generation 0, and the child
/// generation 1.
fn with_child() -> Table {
    let mut t = table(4, 1);
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(1));
    t
}

/// The root's flush at `generation`.
fn root_flush(generation: u64) -> Flush {
    Flush::Invalidate {
        partition: 0,
        generation,
    }
}

#[test]
fn a_retype_that_splits_nothing_after_a_failed_deposit_still_has_the_root_flushed_first() {
    // The deposit's hide fails, and may have split pages without an invalidation.
    let mut t = with_child();
    t.root.ept.full.set(true);
    assert_eq!(
        t.deposit_memory(0x400, Ghost::assume_new()).0,
        Err(Error::InsufficientMemory)
    );
    assert!(t.cpus.flushes.is_empty());
    t.root.ept.full.set(false);
    assert_eq!(t.retype_root(&7, Ghost::assume_new()).0, Ok(true));
    assert_eq!(*t.root_mtrrs(), 7);
    assert_eq!(t.cpus.flushes, [root_flush(2), root_flush(3)]);
    assert_eq!(t.cpus.generations[&0], 3);
    assert_eq!(t.cpus.generations[&1], 1);
    assert!(t.cpus.pending.is_empty());
}

#[test]
fn a_retype_that_splits_has_the_root_flushed_before_and_after_the_types_change() {
    let mut t = with_child();
    t.root.ept.splits.set(true);
    assert_eq!(t.retype_root(&7, Ghost::assume_new()).0, Ok(true));
    assert_eq!(*t.root_mtrrs(), 7);
    assert_eq!(t.cpus.flushes, [root_flush(2), root_flush(3)]);
    assert!(t.cpus.pending.is_empty());
}

#[test]
fn a_retype_that_changes_no_type_still_gives_the_root_two_generations() {
    let mut t = with_child();
    assert_eq!(t.retype_root(&0, Ghost::assume_new()).0, Ok(false));
    assert_eq!(t.cpus.flushes, [root_flush(2), root_flush(3)]);
    assert_eq!(t.cpus.last, 3);
}

#[test]
fn a_retype_without_tables_for_its_splits_changes_no_type() {
    let mut t = with_child();
    t.root.ept.full.set(true);
    t.root.ept.splits.set(true);
    assert_eq!(t.retype_root(&7, Ghost::assume_new()).0, Err(NoMemory));
    assert_eq!(*t.root_mtrrs(), 0);
    assert_eq!(t.cpus.flushes, [root_flush(3)]);
    assert_eq!(t.cpus.generations[&0], 3);
}
