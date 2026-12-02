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

#[test]
fn checksum_wraps_modulo_256() {
    assert_eq!(checksum(&[]), 0);
    assert_eq!(checksum(&[0xff, 0x02]), 1);
}

#[test]
fn validate_returns_exactly_the_table() {
    let mut bytes = table(b"TEST", 1, &[1, 2, 3]);
    bytes.extend_from_slice(&[0xee; 8]);
    assert_eq!(validate(&bytes, *b"TEST", 36), Ok(&bytes[..39]));
}

#[test]
fn validate_rejects_malformed_tables() {
    let good = table(b"TEST", 1, &[0; 8]);
    assert_eq!(validate(&good[..35], *b"TEST", 36), Err(Error::Truncated));
    assert_eq!(validate(&good[..43], *b"TEST", 36), Err(Error::Truncated));
    assert_eq!(validate(&good, *b"OTHR", 36), Err(Error::Signature));
    assert_eq!(validate(&good, *b"TEST", 48), Err(Error::Length));
    let mut corrupt = good.clone();
    corrupt[40] ^= 1;
    assert_eq!(validate(&corrupt, *b"TEST", 36), Err(Error::Checksum));
    let mut short = good.clone();
    short[4..8].copy_from_slice(&35u32.to_le_bytes());
    assert_eq!(validate(&short, *b"TEST", 36), Err(Error::Length));
}
