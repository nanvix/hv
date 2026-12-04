// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

extern crate std;

#[test]
fn codes_round_trip() {
    for m in [
        MemType::Uncacheable,
        MemType::WriteCombining,
        MemType::WriteThrough,
        MemType::WriteProtected,
        MemType::WriteBack,
    ] {
        assert_eq!(MemType::from_code(m.code()), Some(m));
    }
    for code in [2u8, 3, 7, 8, 0xff] {
        assert_eq!(MemType::from_code(code), None);
    }
}
