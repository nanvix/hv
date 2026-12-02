// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Region, RegionKind, check};

const LIMIT: u64 = 1 << 36;

fn region(start: u64, pages: u64, kind: RegionKind) -> Region {
    Region { start, pages, kind }
}

#[test]
fn accepts_sorted_disjoint_regions() {
    assert!(check(&[], LIMIT));
    let regions = [
        region(0, 0xa0, RegionKind::Ram),
        region(0x100, 0x700, RegionKind::Hv),
        region(0x800, 0x10, RegionKind::Reserved),
        region(LIMIT - 1, 1, RegionKind::Ram),
    ];
    assert!(check(&regions, LIMIT));
}

#[test]
fn rejects_empty_overlapping_unsorted_and_out_of_range_regions() {
    let a = region(0x100, 0x10, RegionKind::Ram);
    assert!(!check(&[region(0x10, 0, RegionKind::Ram)], LIMIT));
    assert!(!check(&[a, region(0x10f, 1, RegionKind::Hv)], LIMIT));
    assert!(!check(&[a, region(0x10, 1, RegionKind::Hv)], LIMIT));
    assert!(!check(&[region(LIMIT - 1, 2, RegionKind::Ram)], LIMIT));
    assert!(!check(&[region(1, u64::MAX, RegionKind::Ram)], u64::MAX));
}
