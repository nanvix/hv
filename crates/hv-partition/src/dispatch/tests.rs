// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_mm::frames::Frames;
use hv_mm::region::{Region, RegionKind};
use hv_mm::table::FrameTable;

use super::*;
use crate::doubles::ports::{Cpus, Domain, RootMap, Space, ram};
use crate::doubles::vps::Directory;
use crate::partition::TSC_OFFSET;

type Table = Partitions<Space, Cpus, RootMap, Domain, Directory>;

/// A table with `capacity` slots, the root's included, over RAM at frames 0..0x100 and hv's memory
/// at 0x100..0x200, whose pool holds the root's deposits of frames 0x80..0x84, and whose root EPT's
/// root table is hv's frame 0x100.
fn table(capacity: usize) -> Table {
    let regions = [
        Region {
            start: 0,
            pages: 0x100,
            kind: RegionKind::Ram,
        },
        Region {
            start: 0x100,
            pages: 0x100,
            kind: RegionKind::Hv,
        },
    ];
    let mut frames = Frames::new(FrameTable::new(&regions, 1 << 24), 16, ram());
    let deposits = 0x80..0x84;
    for frame in deposits.clone() {
        assert_eq!(frames.deposit(frame), Ok(()));
    }
    let ept = RootMap {
        hidden: deposits.clone().collect(),
        root: 0x100 << 12,
        ..RootMap::default()
    };
    let iommu = Domain {
        map: RootMap {
            hidden: deposits.collect(),
            ..RootMap::default()
        },
        ..Domain::default()
    };
    Partitions::new(
        frames,
        capacity,
        Cpus::default(),
        ept,
        iommu,
        Directory::default(),
    )
    .unwrap()
}

fn pre() -> Ghost<State> {
    Ghost::assume_new()
}

const READ_EXECUTE: Access = Access(access::READ.0 | access::EXECUTE.0);
const READ_WRITE: Access = Access(access::READ.0 | access::WRITE.0);

#[test]
fn refuses_partition_calls_with_the_status_of_their_reason() {
    let mut t = table(2);
    assert_eq!(PartitionCalls::create_partition(&mut t, pre()).0, Ok(1));
    assert_eq!(
        PartitionCalls::create_partition(&mut t, pre()).0,
        Err(code::NO_RESOURCES)
    );
    assert_eq!(
        PartitionCalls::delete_partition(&mut t, pre(), 2).0,
        Err(code::INVALID_PARTITION_ID)
    );
    assert_eq!(
        PartitionCalls::get_property(&t, pre(), 1, TSC_OFFSET + 1),
        Err(code::UNKNOWN_PROPERTY)
    );
    assert_eq!(
        PartitionCalls::finalize_partition(&mut t, pre(), 1).0,
        Ok(())
    );
    assert_eq!(
        PartitionCalls::set_property(&mut t, pre(), 1, TSC_OFFSET, 7).0,
        Err(code::INVALID_PARTITION_STATE)
    );
}

#[test]
fn refuses_reps_with_the_status_of_their_reason() {
    let mut t = table(3);
    assert_eq!(PartitionCalls::create_partition(&mut t, pre()).0, Ok(1));
    MemoryCalls::begin_reps(&mut t, pre());
    assert_eq!(
        MemoryCalls::map_gpa(&mut t, pre(), 1, 0, 0x10, READ_WRITE, false).0,
        Ok(())
    );
    assert_eq!(
        MemoryCalls::map_gpa(&mut t, pre(), 1, 0, 0x11, READ_WRITE, false).0,
        Err(code::OBJECT_IN_USE)
    );
    assert_eq!(
        MemoryCalls::map_gpa(&mut t, pre(), 1, 1, 0x100, READ_WRITE, false).0,
        Err(code::ACCESS_DENIED)
    );
    assert_eq!(
        MemoryCalls::map_gpa(&mut t, pre(), 2, 1, 0x11, READ_WRITE, false).0,
        Err(code::INVALID_PARTITION_ID)
    );
    assert_eq!(
        MemoryCalls::protect_gpa(&mut t, pre(), 1, 1, READ_WRITE, false).0,
        Err(code::INVALID_PARAMETER)
    );
    assert_eq!(
        MemoryCalls::query_gpa(&t, pre(), 2, 0),
        Err(code::INVALID_PARTITION_ID)
    );
    assert_eq!(
        MemoryCalls::deposit(&mut t, pre(), 0x10).0,
        Err(code::OBJECT_IN_USE)
    );
    assert_eq!(
        MemoryCalls::deposit(&mut t, pre(), 0x100).0,
        Err(code::ACCESS_DENIED)
    );
    assert!(matches!(
        MemoryCalls::withdraw(&mut t, pre()).0,
        Ok(0x80..0x84)
    ));
    assert!(matches!(
        MemoryCalls::withdraw(&mut t, pre()).0,
        Ok(0x80..0x84)
    ));
    assert_eq!(
        MemoryCalls::withdraw(&mut t, pre()).0,
        Err(code::NO_RESOURCES)
    );
    MemoryCalls::end_reps(&mut t, pre());
    assert_eq!(
        PartitionCalls::delete_partition(&mut t, pre(), 1).0,
        Err(code::OBJECT_IN_USE)
    );
}

#[test]
fn passes_the_abi_access_rights_both_ways() {
    let mut t = table(2);
    assert_eq!(PartitionCalls::create_partition(&mut t, pre()).0, Ok(1));
    MemoryCalls::begin_reps(&mut t, pre());
    assert_eq!(
        MemoryCalls::map_gpa(&mut t, pre(), 1, 5, 0x10, READ_EXECUTE, false).0,
        Ok(())
    );
    assert_eq!(
        MemoryCalls::query_gpa(&t, pre(), 1, 5),
        Ok(Some((0x10, READ_EXECUTE)))
    );
    assert_eq!(
        MemoryCalls::protect_gpa(&mut t, pre(), 1, 5, READ_WRITE, false).0,
        Ok(())
    );
    assert_eq!(
        MemoryCalls::query_gpa(&t, pre(), 1, 5),
        Ok(Some((0x10, READ_WRITE)))
    );
    assert_eq!(MemoryCalls::query_gpa(&t, pre(), 1, 6), Ok(None));
    MemoryCalls::end_reps(&mut t, pre());
}

#[test]
fn reports_the_counters_or_why_there_are_none() {
    let mut t = table(3);
    assert_eq!(PartitionCalls::create_partition(&mut t, pre()).0, Ok(1));
    MemoryCalls::begin_reps(&mut t, pre());
    assert_eq!(
        MemoryCalls::map_gpa(&mut t, pre(), 1, 0, 0x10, READ_WRITE, false).0,
        Ok(())
    );
    MemoryCalls::end_reps(&mut t, pre());
    let stats = PartitionStats {
        vps: 0,
        mapped_pages: 1,
        pool_frames: 2,
    };
    assert_eq!(t.partition_stats(pre(), 1), Ok(stats));
    assert_eq!(t.partition_stats(pre(), 2), Err(code::INVALID_PARTITION_ID));
    assert_eq!(t.vp_stats(pre(), 2, 0), Err(code::INVALID_PARTITION_ID));
    assert_eq!(t.vp_stats(pre(), 1, 0), Err(code::INVALID_VP_INDEX));
}
