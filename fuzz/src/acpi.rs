// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Input fix-ups for the ACPI parsers' targets, `acpi-<table>`: hv-acpi's parsers, on the tables
//! that the firmware hands hv.
//!
//! Every target parses the fuzzer's input twice: as it is, and fixed up into a table whose
//! signature, length, and checksum are right, so that the parser gets past its header checks and
//! the fuzzer explores the table's contents.

/// `data` as a table with this signature, its own size as its length, and a correct checksum.
pub fn table(signature: &[u8; 4], data: &[u8]) -> Vec<u8> {
    let mut t = data.to_vec();
    t.resize(t.len().max(36), 0);
    t[..4].copy_from_slice(signature);
    let len = u32::try_from(t.len()).unwrap();
    t[4..8].copy_from_slice(&len.to_le_bytes());
    fix_checksum(&mut t, 9);
    t
}

/// `data` as an RSDP with a correct signature and checksums.
pub fn rsdp(data: &[u8]) -> Vec<u8> {
    let mut p = data.to_vec();
    p.resize(p.len().max(20), 0);
    p[..8].copy_from_slice(b"RSD PTR ");
    fix_checksum(&mut p[..20], 8);
    if p.len() >= 36 {
        fix_checksum(&mut p[..36], 32);
    }
    p
}

/// Sets `t[at]` so that `t` sums to zero.
fn fix_checksum(t: &mut [u8], at: usize) {
    t[at] = 0;
    t[at] = t
        .iter()
        .fold(0u8, |sum, b| sum.wrapping_add(*b))
        .wrapping_neg();
}
