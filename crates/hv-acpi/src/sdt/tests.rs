// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::testing::table;

#[test]
fn header_fields_come_from_their_offsets() {
    let t = table(b"TEST", 2, &[0xaa; 4]);
    let h = SdtHeader::parse(&t).unwrap();
    assert_eq!(h.signature, *b"TEST");
    assert_eq!(h.length, 40);
    assert_eq!(h.revision, 2);
    assert_eq!(h.checksum, t[9]);
    assert_eq!(h.oem_id, *b"HVTEST");
    assert_eq!(h.oem_table_id, *b"HVTABLE ");
    assert_eq!(h.oem_revision, 1);
    assert_eq!(h.creator_id, *b"HVCR");
    assert_eq!(h.creator_revision, 2);
}

#[test]
fn header_needs_36_bytes() {
    assert_eq!(SdtHeader::parse(&[0; 35]), Err(Error::Truncated));
}
