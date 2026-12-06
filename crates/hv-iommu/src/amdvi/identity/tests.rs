// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

const fn frames(start: u64, end: u64) -> Frames {
    Frames { start, end }
}

#[test]
fn leaves_out_ones_and_the_ht_range_beside_hv() {
    // hv's pool around the page of ones, and its image; 1.5 TiB of memory.
    let hv = [
        frames(0x100, 0x200),
        frames(0x8000, 0x8010),
        frames(0x8011, 0x8100),
    ];
    let bound = 0x1800_0000;
    assert_eq!(
        keep(&hv, Some(0x8010), bound).unwrap(),
        [
            frames(0x100, 0x200),
            frames(0x8000, 0x8010),
            frames(0x8010, 0x8011),
            frames(0x8011, 0x8100),
            frames(HT_START, HT_END),
        ]
    );
}

#[test]
fn clips_the_ht_range_to_the_bound_and_drops_it_below() {
    let hv = [frames(0x100, 0x200)];
    assert_eq!(
        keep(&hv, None, 0xfe0_0000).unwrap(),
        [frames(0x100, 0x200), frames(HT_START, 0xfe0_0000)]
    );
    // Below 1012 GiB the range is above the bound, and so is a page of ones there.
    assert_eq!(
        keep(&hv, Some(0x4_0000), 0x4_0000).unwrap(),
        [frames(0x100, 0x200)]
    );
}

#[test]
fn refuses_overlaps_and_unsorted_runs() {
    let hv = [frames(0x100, 0x200)];
    assert_eq!(keep(&hv, Some(0x150), 0x1000), None);
    assert_eq!(
        keep(&[frames(0xfc0_0000, 0xfd0_0001)], None, 0x1000_0000),
        None
    );
    assert_eq!(
        keep(&[frames(0x300, 0x400), frames(0x100, 0x200)], None, 0x1000),
        None
    );
}
