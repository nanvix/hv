// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use alloc::vec;

use super::*;
use crate::region::{Region, RegionKind};
use crate::table::build::LOW_FRAMES;

const LIMIT: u64 = 1 << 24;

fn range(start: u64, end: u64) -> Range {
    Range {
        start,
        pages: end - start,
    }
}

/// Low RAM, hv's memory, a little RAM between two ranges of hv's, and the IOMMU's registers.
fn table() -> FrameTable {
    let region = |start, pages, kind| Region { start, pages, kind };
    let regions = [
        region(0, 0xa0, RegionKind::Ram),
        region(0x100, 0x100, RegionKind::Hv),
        region(0x200, 0x10, RegionKind::Ram),
        region(0x210, 0x10, RegionKind::Hv),
    ];
    let mut table = FrameTable::new(&regions, LIMIT);
    assert_eq!(table.claim(0xf_ed90, 1), Ok(()));
    table
}

#[test]
fn a_run_ends_where_the_owner_changes() {
    let table = table();
    assert_eq!(table.run(0), (Owner::Root, 0xa0));
    assert_eq!(table.run(0x50), (Owner::Root, 0xa0));
    assert_eq!(table.run(0xa0), (Owner::Reserved, 0x100));
    assert_eq!(table.run(0x100), (Owner::Hv, 0x200));
    assert_eq!(table.run(0x220), (Owner::Reserved, 0xf_ed90));
    assert_eq!(table.run(0xf_ed90), (Owner::Hv, 0xf_ed91));
    // Reserved frames run on past the codes, up to the limit.
    assert_eq!(table.run(0xf_ed91), (Owner::Reserved, LIMIT));
    assert_eq!(table.run(LOW_FRAMES + 5), (Owner::Reserved, LIMIT));
}

#[test]
fn runs_are_exactly_an_owners_frames() {
    let table = table();
    assert_eq!(
        table.runs(Owner::Hv, LIMIT),
        vec![
            range(0x100, 0x200),
            range(0x210, 0x220),
            range(0xf_ed90, 0xf_ed91)
        ]
    );
    assert_eq!(table.runs(Owner::Hv, 0x180), vec![range(0x100, 0x180)]);
    assert_eq!(
        table.runs(Owner::Root, LIMIT),
        vec![range(0, 0xa0), range(0x200, 0x210)]
    );
    assert_eq!(
        table.runs(Owner::Reserved, LIMIT),
        vec![
            range(0xa0, 0x100),
            range(0x220, 0xf_ed90),
            range(0xf_ed91, LIMIT)
        ]
    );
    assert_eq!(table.runs(Owner::Shared { child: 1 }, LIMIT), vec![]);
    assert_eq!(table.runs(Owner::Root, 0), vec![]);
}

#[test]
fn count_is_the_number_of_an_owners_frames() {
    let table = table();
    assert_eq!(table.count(Owner::Root, LIMIT), 0xb0);
    assert_eq!(table.count(Owner::Hv, LIMIT), 0x111);
    assert_eq!(table.count(Owner::Hv, 0x180), 0x80);
    // Every other frame is reserved, up to the limit.
    assert_eq!(table.count(Owner::Reserved, LIMIT), LIMIT - 0xb0 - 0x111);
    assert_eq!(table.count(Owner::Reserved, 0x100), 0x60);
    assert_eq!(table.count(Owner::Shared { child: 1 }, LIMIT), 0);
    assert_eq!(table.count(Owner::Root, 0), 0);
}
