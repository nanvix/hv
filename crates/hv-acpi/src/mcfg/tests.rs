// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::testing::table;

#[test]
fn lists_the_allocations_and_ignores_a_partial_one() {
    let mut body = vec![0; 8];
    for (base, segment, end_bus) in [(0xe000_0000u64, 0u16, 0xff), (0x2_0000_0000, 1, 0x3f)] {
        body.extend_from_slice(&base.to_le_bytes());
        body.extend_from_slice(&segment.to_le_bytes());
        body.extend_from_slice(&[0, end_bus, 0, 0, 0, 0]);
    }
    body.extend_from_slice(&[0xff; 4]);
    let bytes = table(b"MCFG", 1, &body);
    let m = Mcfg::parse(&bytes).unwrap();
    assert_eq!(
        m.allocations().collect::<Vec<_>>(),
        [
            McfgAllocation {
                base_address: 0xe000_0000,
                segment: 0,
                start_bus: 0,
                end_bus: 0xff
            },
            McfgAllocation {
                base_address: 0x2_0000_0000,
                segment: 1,
                start_bus: 0,
                end_bus: 0x3f
            },
        ]
    );
}

#[test]
fn rejects_a_table_without_the_reserved_field() {
    assert_eq!(
        Mcfg::parse(&table(b"MCFG", 1, &[0; 7])).err(),
        Some(Error::Length)
    );
}
