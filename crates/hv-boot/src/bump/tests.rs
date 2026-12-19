// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::Bump;

#[test]
fn aligns_each_block_after_the_previous_one() {
    let mut bump = Bump::new(0x1003, 0x2000);
    assert_eq!(bump.alloc(5, 1), Some(0x1003));
    assert_eq!(bump.alloc(16, 8), Some(0x1008));
    assert_eq!(bump.alloc(0x100, 0x1000), None);
    assert_eq!(bump.alloc(8, 8), Some(0x1018));
}

#[test]
fn hands_out_the_range_up_to_its_end() {
    let mut bump = Bump::new(0x1000, 0x3000);
    assert_eq!(bump.alloc(0x1000, 0x1000), Some(0x1000));
    assert_eq!(bump.alloc(0x1000, 0x1000), Some(0x2000));
    assert_eq!(bump.alloc(1, 1), None);
    assert_eq!(bump.alloc(0, 1), Some(0x3000));
}

#[test]
fn hands_out_a_block_below_a_limit_or_nothing() {
    let mut bump = Bump::new(0x1000, 0x10_0000);
    assert_eq!(bump.alloc_below(0x1000, 0x4000, 0x8000), Some(0x4000));
    // The next aligned block would end past the limit, so nothing changes.
    assert_eq!(bump.alloc_below(0x4000, 0x4000, 0x8000), None);
    assert_eq!(bump.alloc(0x1000, 0x1000), Some(0x5000));
    // A block may end at the limit.
    assert_eq!(bump.alloc_below(0x1000, 0x1000, 0x7000), Some(0x6000));
    assert_eq!(bump.alloc_below(0x1000, 1, 0x7000), None);
    assert_eq!(bump.alloc(0x1000, 1), Some(0x7000));
}
