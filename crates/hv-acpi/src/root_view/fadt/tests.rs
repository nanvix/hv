// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::sdt::HEADER_LEN;
use crate::testing::{Memory, fix_checksum, table as new_table};

const DSDT: u64 = 0x2000;
const FACS: u64 = 0x3000;

/// An ACPI 2.0 FADT, with these FACS and DSDT addresses at 32 and 64 bits.
fn fadt(facs: u32, dsdt: u32, x_facs: u64, x_dsdt: u64) -> Vec<u8> {
    let mut body = vec![0; 244 - HEADER_LEN];
    body[..4].copy_from_slice(&facs.to_le_bytes());
    body[4..8].copy_from_slice(&dsdt.to_le_bytes());
    body[132 - HEADER_LEN..140 - HEADER_LEN].copy_from_slice(&x_facs.to_le_bytes());
    body[140 - HEADER_LEN..148 - HEADER_LEN].copy_from_slice(&x_dsdt.to_le_bytes());
    new_table(b"FACP", 3, &body)
}

/// A FACS of `len` bytes that says it's `length` bytes long.
fn facs(len: usize, length: u32) -> Vec<u8> {
    let mut f = vec![0; len];
    f[..4].copy_from_slice(b"FACS");
    f[4..8].copy_from_slice(&length.to_le_bytes());
    f
}

/// A DSDT at `DSDT` and a FACS at `FACS`.
fn memory() -> Memory {
    Memory(vec![
        (DSDT, new_table(b"DSDT", 2, &[0x10, 0x05])),
        (FACS, facs(64, 64)),
    ])
}

#[test]
fn accepts_an_fadt_whose_tables_are_valid_or_absent() {
    let fadts = [
        fadt(0x3000, 0x2000, 0, 0x2000),
        fadt(0, 0, 0x3000, 0x2000),
        fadt(0, 0, 0, 0),
    ];
    for t in fadts {
        assert_eq!(check(&memory(), &t), Ok(()));
    }
    let acpi_1 = new_table(b"FACP", 1, &[0; crate::fadt::MIN_LEN - HEADER_LEN]);
    assert_eq!(check(&memory(), &acpi_1), Ok(()));
}

#[test]
fn checks_every_dsdt_and_facs_address() {
    let mut memory = memory();
    let mut corrupt = new_table(b"DSDT", 2, &[0x10, 0x05]);
    corrupt[HEADER_LEN] ^= 1;
    memory.0.extend([
        (0x4000, new_table(b"SSDT", 2, &[])),
        (0x5000, corrupt),
        (0x6000, facs(64, 63)),
        (0x7000, facs(64, 65)),
        (0x8000, facs(63, 64)),
        (0x9000, new_table(b"DSDT", 2, &[0; 28])),
    ]);
    let cases = [
        (fadt(0, 0x1000, 0, 0), Error::Address),
        (fadt(0, 0x2000, 0, 0x5000), Error::Checksum),
        (fadt(0, 0x4000, 0, 0x2000), Error::Signature),
        (fadt(0x6000, 0, 0, 0), Error::Length),
        (fadt(0x3000, 0, 0x7000, 0), Error::Truncated),
        (fadt(0x8000, 0, 0, 0), Error::Truncated),
        (fadt(0, 0, 0x9000, 0), Error::Signature),
        (fadt(0, 0, 0xa000, 0), Error::Address),
    ];
    for (t, error) in cases {
        assert_eq!(check(&memory, &t), Err(error));
    }
}

#[test]
fn rejects_an_invalid_fadt() {
    let mut t = fadt(0, 0, 0, 0);
    t[100] = 1;
    assert_eq!(check(&memory(), &t), Err(Error::Checksum));
    t[100] = 0;
    t[4] = 100;
    fix_checksum(&mut t[..100], 9);
    assert_eq!(check(&memory(), &t[..100]), Err(Error::Length));
}
