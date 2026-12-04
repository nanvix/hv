// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{LARGE_PAGES, fault_order, large};

/// The frames that `pages` pages, faulted in `order`, get from an allocator that hands out the
/// frames from `first` in order, upward or downward.
fn allocate(
    order: impl Iterator<Item = usize>,
    pages: usize,
    first: u64,
    upward: bool,
) -> Vec<u64> {
    let mut frames = vec![0; pages];
    for (time, page) in order.enumerate() {
        let time = time as u64;
        frames[page] = if upward { first + time } else { first - time };
    }
    frames
}

#[test]
fn faults_pages_in_so_that_frames_in_order_make_no_large_page() {
    let pages = 4 * LARGE_PAGES;
    let mut order: Vec<_> = fault_order(pages).collect();
    order.sort_unstable();
    assert!(
        order.into_iter().eq(0..pages),
        "a page faults in twice, or never"
    );
    // The frames from a 2 MiB-aligned one, upward, and the same frames downward.
    let bottom = 64 * LARGE_PAGES as u64;
    let top = bottom + pages as u64 - 1;
    for (first, upward) in [(bottom, true), (top, false)] {
        let frames = allocate(fault_order(pages), pages, first, upward);
        assert!(!frames.chunks(LARGE_PAGES).any(large), "upward: {upward}");
    }
    // Faulted in one after another, the pages would get large pages' frames.
    let frames = allocate(0..pages, pages, bottom, true);
    assert!(frames.chunks(LARGE_PAGES).all(large));
}

#[test]
fn takes_only_contiguous_frames_from_a_2_mib_aligned_one_for_a_large_page() {
    let first = 3 * LARGE_PAGES as u64;
    let aligned: Vec<u64> = (first..).take(LARGE_PAGES).collect();
    assert!(large(&aligned));
    let unaligned: Vec<u64> = aligned.iter().map(|frame| frame + 1).collect();
    assert!(!large(&unaligned));
    let mut swapped = aligned.clone();
    swapped.swap(1, 2);
    assert!(!large(&swapped));
    assert!(!large(&aligned[1..]), "fewer frames than a large page's");
    // Frames that pagemap hides, from anyone but root.
    assert!(!large(&[0; LARGE_PAGES]));
}
