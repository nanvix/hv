// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::testing::fix_checksum;

fn rsdp(revision: u8) -> Vec<u8> {
    let mut b = Vec::from(*b"RSD PTR ");
    b.push(0);
    b.extend_from_slice(b"HVTEST");
    b.push(revision);
    b.extend_from_slice(&0x7fb7_d074u32.to_le_bytes());
    b.extend_from_slice(&36u32.to_le_bytes());
    b.extend_from_slice(&0x7fb7_d0e8u64.to_le_bytes());
    b.extend_from_slice(&[0; 4]);
    fix_checksum(&mut b[..20], 8);
    fix_checksum(&mut b, 32);
    b
}

#[test]
fn revision_2_has_an_xsdt() {
    let p = Rsdp::parse(&rsdp(2)).unwrap();
    assert_eq!(p.oem_id, *b"HVTEST");
    assert_eq!(p.revision, 2);
    assert_eq!(p.rsdt_address, 0x7fb7_d074);
    assert_eq!(p.xsdt_address, Some(0x7fb7_d0e8));
}

#[test]
fn revision_0_needs_only_20_bytes() {
    let p = Rsdp::parse(&rsdp(0)[..20]).unwrap();
    assert_eq!(p.xsdt_address, None);
}

#[test]
fn both_checksums_must_hold() {
    let mut b = rsdp(2);
    b[33] ^= 1;
    assert_eq!(Rsdp::parse(&b), Err(Error::Checksum));
    b[33] ^= 1;
    b[19] ^= 1;
    assert_eq!(Rsdp::parse(&b), Err(Error::Checksum));
}

#[test]
fn rejects_short_or_unsigned_input() {
    assert_eq!(Rsdp::parse(&rsdp(2)[..35]), Err(Error::Truncated));
    assert_eq!(Rsdp::parse(&rsdp(0)[..19]), Err(Error::Truncated));
    let mut b = rsdp(2);
    b[0] = b'X';
    assert_eq!(Rsdp::parse(&b), Err(Error::Signature));
}
