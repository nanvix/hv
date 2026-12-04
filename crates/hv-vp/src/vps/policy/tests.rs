// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

#[test]
fn handles_needs_every_msr_of_the_range() {
    assert!(handles(0x174, 0x176) && !handles(0x174, 0x177));
    assert!(handles(0xc000_0080, 0xc000_0084));
    assert!(handles(0x48, 0x49));
    assert!(!handles(0x10, 0x10) && !handles(0, u32::MAX));
}

#[test]
fn bits_are_the_handleable_msrs_of_the_ranges() {
    assert_eq!(bits(&[]), 0);
    assert_eq!(bits(&[(0x174, 0x176), (0xc000_0100, 0xc000_0103)]), 0xf007);
    assert_eq!(bits(&[(0xda0, 0xda0), (0x10, 0x20)]), 0x40);
    assert_eq!(bits(&[(0x49, 0x49)]), 1 << 16);
    assert_eq!(bits(&[(0, u32::MAX)]), all());
    assert_eq!(all(), (1 << HANDLEABLE_MSRS.len()) - 1);
}
