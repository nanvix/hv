// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

#[test]
fn valid_rights_are_readable_or_executable_and_write_needs_read() {
    let rights = |bits: u64| Access(bits).is_valid();
    assert!(rights(0b001) && rights(0b011) && rights(0b100) && rights(0b101) && rights(0b111));
    assert!(!rights(0) && !rights(0b010) && !rights(0b110) && !rights(0b1001));
}

#[test]
fn mappings_decode_the_frame_and_the_rights() {
    let mapping = GpaMapping(0x1234_5000 | Access::READ.0 | Access::EXECUTE.0);
    assert!(mapping.is_mapped() && !GpaMapping(0).is_mapped());
    assert_eq!(mapping.frame(), 0x12345);
    assert_eq!(mapping.access(), Access(0b101));
}
