// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::testing::table;

#[test]
fn lists_64_bit_addresses_and_ignores_a_partial_entry() {
    let body = [&0x1_0000_0000u64.to_le_bytes()[..], &[0xff; 4]].concat();
    let bytes = table(b"XSDT", 1, &body);
    let xsdt = Xsdt::parse(&bytes).unwrap();
    assert_eq!(xsdt.header().length, 48);
    assert_eq!(xsdt.entries().collect::<Vec<_>>(), [0x1_0000_0000]);
}

#[test]
fn checks_the_signature() {
    assert_eq!(
        Xsdt::parse(&table(b"RSDT", 1, &[])).err(),
        Some(Error::Signature)
    );
}
