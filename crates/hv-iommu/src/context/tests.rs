// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

#[test]
fn encodes_hvs_entries() {
    assert_eq!(
        root_entry(0x1234_5000),
        Entry128 {
            lo: 0x1234_5001,
            hi: 0
        }
    );
    // Present, translation type 00b, AW = 2 (4-level), domain 1.
    assert_eq!(
        context_entry(0x6789_a000, ROOT_DID),
        Entry128 {
            lo: 0x6789_a001,
            hi: 0x102
        }
    );
}
