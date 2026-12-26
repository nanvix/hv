// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_mm::table::Owner;

use super::*;
use crate::doubles::ports::Flush;
use crate::partition::tests::Table;

const RW: Rights = Rights {
    read: true,
    write: true,
    execute: false,
};

/// A table with two children, over RAM at frames 0..0x100 and 0x400..0x800 and hv's memory at
/// 0x100..0x200, whose pool holds the root's deposits of frames 0x80..0x88.
fn table() -> Table {
    let mut t = crate::partition::tests::table(4, 8);
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(1));
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(2));
    t
}

fn map_rw(t: &mut Table, p: u64, gfn: u64, frame: u64) -> Result<(), Error> {
    t.map_gpa(p, gfn, frame, RW, false, Ghost::assume_new()).0
}

/// Maps guest frame `gfn` of child `p` to root frame `frame`.
fn map(t: &mut Table, p: u64, gfn: u64, frame: u64) {
    assert_eq!(map_rw(t, p, gfn, frame), Ok(()));
}

fn protect(t: &mut Table, p: u64, gfn: u64, rights: Rights) -> Result<(), Error> {
    t.protect_gpa(p, gfn, rights, false, Ghost::assume_new()).0
}

fn unmap(t: &mut Table, p: u64, gfn: u64) -> Result<(), Error> {
    t.unmap_gpa(p, gfn, false, Ghost::assume_new()).0
}

/// Maps the large page of child `p` from guest frame `gfn` on to the root frames from `frame` on.
fn map_large(t: &mut Table, p: u64, gfn: u64, frame: u64) -> Result<(), Error> {
    t.map_gpa(p, gfn, frame, RW, true, Ghost::assume_new()).0
}

fn protect_large(t: &mut Table, p: u64, gfn: u64, rights: Rights) -> Result<(), Error> {
    t.protect_gpa(p, gfn, rights, true, Ghost::assume_new()).0
}

fn unmap_large(t: &mut Table, p: u64, gfn: u64) -> Result<(), Error> {
    t.unmap_gpa(p, gfn, true, Ghost::assume_new()).0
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
fn reps_that_take_pool_frames_carry_out_the_pending_invalidation_first() {
    let mut t = table();
    map(&mut t, 1, 0x1000, 0x20);
    assert_eq!(unmap(&mut t, 1, 0x1000), Ok(()));
    assert!(t.cpus.flushes.is_empty());
    map(&mut t, 2, 0x1000, 0x21);
    let first = Flush::Invalidate {
        partition: 1,
        generation: 3,
    };
    assert_eq!(t.cpus.flushes, [first]);
    assert_eq!(unmap(&mut t, 2, 0x1000), Ok(()));
    assert!(t.withdraw_memory(Ghost::assume_new()).0.is_ok());
    let second = Flush::Invalidate {
        partition: 2,
        generation: 4,
    };
    assert_eq!(t.cpus.flushes, [first, second]);
    assert_eq!(t.end_reps(), Ok(()));
    assert_eq!(t.cpus.flushes, [first, second]);
}

#[test]
fn reps_take_no_pool_frame_while_a_drain_is_pending() {
    let mut t = table();
    assert_eq!(t.deposit_memory(0x10, Ghost::assume_new()).0, Ok(()));
    // The maps carry out the root's invalidation, but an IOTLB may still cache the deposited frame.
    assert_eq!(
        map_rw(&mut t, 1, 0x1000, 0x20),
        Err(Error::InsufficientMemory)
    );
    assert_eq!(
        map_large(&mut t, 1, 0x200, 0x400),
        Err(Error::InsufficientMemory)
    );
    assert_eq!(
        t.cpus.flushes,
        [Flush::Invalidate {
            partition: 0,
            generation: 3
        }]
    );
    assert_eq!(t.root.iommu.drains, 0);
    assert_eq!(t.child_at(1).space.lookup(0x1000), None);
    assert_eq!(t.end_reps(), Ok(()));
    assert_eq!(t.root.iommu.drains, 1);
    map(&mut t, 1, 0x1000, 0x20);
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
        t.map_gpa(1, 0x10, 0x20, execute_only, false, Ghost::assume_new())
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

#[test]
fn a_large_mapping_shares_512_frames_with_the_child_at_once() {
    let mut t = table();
    assert_eq!(map_large(&mut t, 1, 0x200, 0x400), Ok(()));
    for i in [0, 1, 0x1ff] {
        assert_eq!(
            t.frames.table().owner(0x400 + i),
            Owner::Shared { child: 1 }
        );
        assert_eq!(t.query_gpa(1, 0x200 + i), Ok(Some((0x400 + i, RW))));
    }
    assert_eq!(t.frames.table().owner(0x600), Owner::Root);
    assert_eq!(t.query_gpa(1, 0x400), Ok(None));
    assert!(t.child_at(1).space.large.contains(&0x200));
    assert_eq!(t.end_reps(), Ok(()));
    assert!(t.cpus.flushes.is_empty());
}

#[test]
fn large_mappings_refuse_misaligned_pages_and_bad_rights() {
    let mut t = table();
    let bad = Err(Error::Invalid(Reason::Parameter));
    assert_eq!(map_large(&mut t, 1, 0x201, 0x400), bad);
    assert_eq!(map_large(&mut t, 1, 0x200, 0x401), bad);
    assert_eq!(map_large(&mut t, 1, MAX_GFN, 0x400), bad);
    let exec_only = Rights {
        read: false,
        write: false,
        execute: true,
    };
    assert_eq!(
        t.map_gpa(1, 0x200, 0x400, exec_only, true, Ghost::assume_new())
            .0,
        bad
    );
    assert_eq!(
        map_large(&mut t, 3, 0x200, 0x400),
        Err(Error::Invalid(Reason::Partition))
    );
    assert_eq!(t.frames.table().owner(0x400), Owner::Root);
}

#[test]
fn large_mappings_refuse_mapped_pages_and_frames_that_are_not_the_roots_alone() {
    let mut t = table();
    map(&mut t, 1, 0x3ff, 0x20);
    let in_use = Err(Error::Invalid(Reason::InUse));
    assert_eq!(map_large(&mut t, 1, 0x200, 0x400), in_use);
    map(&mut t, 2, 0x10, 0x5ff);
    assert_eq!(map_large(&mut t, 1, 0x400, 0x400), in_use);
    let denied = Err(Error::Invalid(Reason::Access));
    for frame in [0x200, 0x800, 1 << 24, u64::MAX - 0x1ff] {
        assert_eq!(map_large(&mut t, 1, 0x400, frame), denied);
    }
    assert_eq!(t.frames.table().owner(0x400), Owner::Root);
    assert_eq!(t.query_gpa(1, 0x400), Ok(None));
}

#[test]
fn a_large_mapping_needs_pool_frames_for_its_tables() {
    let mut t = crate::partition::tests::table(4, 1);
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(1));
    assert_eq!(
        map_large(&mut t, 1, 0x200, 0x400),
        Err(Error::InsufficientMemory)
    );
    assert_eq!(t.frames.table().owner(0x400), Owner::Root);
    assert_eq!(t.query_gpa(1, 0x200), Ok(None));
}

#[test]
fn protecting_a_large_mapping_changes_all_its_pages_at_once() {
    let mut t = table();
    assert_eq!(map_large(&mut t, 1, 0x200, 0x400), Ok(()));
    assert_eq!(protect_large(&mut t, 1, 0x200, RX), Ok(()));
    for i in [0, 0x100, 0x1ff] {
        assert_eq!(t.query_gpa(1, 0x200 + i), Ok(Some((0x400 + i, RX))));
    }
    assert_eq!(t.end_reps(), Ok(()));
    assert_eq!(
        t.cpus.flushes,
        [Flush::Invalidate {
            partition: 1,
            generation: 3
        }]
    );
}

#[test]
fn protecting_large_refuses_pages_that_start_no_large_mapping() {
    let mut t = table();
    assert_eq!(map_large(&mut t, 1, 0x200, 0x400), Ok(()));
    map(&mut t, 1, 0x400, 0x20);
    let bad = Err(Error::Invalid(Reason::Parameter));
    for gfn in [0x201, 0x3ff, 0x400, 0x600] {
        assert_eq!(protect_large(&mut t, 1, gfn, RX), bad);
    }
    let exec_only = Rights {
        read: false,
        write: false,
        execute: true,
    };
    assert_eq!(protect_large(&mut t, 1, 0x200, exec_only), bad);
    assert_eq!(
        protect_large(&mut t, 3, 0x200, RX),
        Err(Error::Invalid(Reason::Partition))
    );
    assert_eq!(t.query_gpa(1, 0x200), Ok(Some((0x400, RW))));
    assert_eq!(t.end_reps(), Ok(()));
    assert!(t.cpus.flushes.is_empty());
}

#[test]
fn unmapping_large_returns_a_large_mappings_512_frames_and_invalidates_once() {
    let mut t = table();
    assert_eq!(map_large(&mut t, 1, 0x200, 0x400), Ok(()));
    let table = t.child_at(1).space.tables[&1];
    assert_eq!(unmap_large(&mut t, 1, 0x200), Ok(()));
    for i in [0, 0x100, 0x1ff] {
        assert_eq!(t.frames.table().owner(0x400 + i), Owner::Root);
        assert_eq!(t.query_gpa(1, 0x200 + i), Ok(None));
    }
    assert_eq!(t.frames.table().owner(table), Owner::Pool { user: None });
    assert!(t.child_at(1).space.large.is_empty());
    assert_eq!(t.end_reps(), Ok(()));
    assert_eq!(
        t.cpus.flushes,
        [Flush::Invalidate {
            partition: 1,
            generation: 3
        }]
    );
}

#[test]
fn unmapping_large_clears_4k_mappings_in_the_page_and_nothing_else() {
    let mut t = table();
    map(&mut t, 1, 0x200, 0x20);
    map(&mut t, 1, 0x3ff, 0x21);
    map(&mut t, 1, 0x400, 0x22);
    assert_eq!(unmap_large(&mut t, 1, 0x200), Ok(()));
    for (gfn, frame) in [(0x200, 0x20), (0x3ff, 0x21)] {
        assert_eq!(t.query_gpa(1, gfn), Ok(None));
        assert_eq!(t.frames.table().owner(frame), Owner::Root);
    }
    assert_eq!(t.query_gpa(1, 0x400), Ok(Some((0x22, RW))));
    assert_eq!(t.frames.table().owner(0x22), Owner::Shared { child: 1 });
    assert_eq!(t.end_reps(), Ok(()));
    assert_eq!(
        t.cpus.flushes,
        [Flush::Invalidate {
            partition: 1,
            generation: 3
        }]
    );
}

#[test]
fn unmapping_large_skips_pages_that_map_nothing_and_refuses_misaligned_ones() {
    let mut t = table();
    map(&mut t, 1, 0x400, 0x22);
    assert_eq!(unmap_large(&mut t, 1, 0x200), Ok(()));
    // The last aligned page of the guest frames' range, whose run of 512 doesn't fit in a u64.
    assert_eq!(unmap_large(&mut t, 1, 0xffff_ffff_ffff_fe00), Ok(()));
    assert_eq!(
        unmap_large(&mut t, 1, 0x401),
        Err(Error::Invalid(Reason::Parameter))
    );
    assert_eq!(
        unmap_large(&mut t, 3, 0x400),
        Err(Error::Invalid(Reason::Partition))
    );
    assert_eq!(t.query_gpa(1, 0x400), Ok(Some((0x22, RW))));
    assert_eq!(t.end_reps(), Ok(()));
    assert!(t.cpus.flushes.is_empty());
    assert_eq!(t.cpus.last, 2);
}

#[test]
fn mapping_refuses_a_vps_run_page_and_large_pages_that_hold_one() {
    let mut t = table();
    // A VP of child 2 whose run page is frames 0x20 and 0x401, as CreateVp registers it.
    t.vps.run_pages.insert((2, 0), [0x20, 0x401]);
    assert_eq!(
        map_rw(&mut t, 1, 0x10, 0x20),
        Err(Error::Invalid(Reason::InUse))
    );
    assert_eq!(
        map_large(&mut t, 1, 0x200, 0x400),
        Err(Error::Invalid(Reason::InUse))
    );
    assert!(t.child_at(1).space.translations.is_empty());
    assert!(t.child_at(1).space.tables.is_empty());
    assert_eq!(t.frames.table().owner(0x400), Owner::Root);
    map(&mut t, 1, 0x10, 0x21);
    assert_eq!(map_large(&mut t, 1, 0x200, 0x600), Ok(()));
}
