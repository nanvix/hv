// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Builders for the tables that unit tests parse.
use crate::root_view::AcpiMemory;

/// Tables at their physical addresses, each in an ACPI region of its own.
pub struct Memory(pub Vec<(u64, Vec<u8>)>);

impl AcpiMemory for Memory {
    fn bytes_at(&self, address: u64) -> Option<&[u8]> {
        self.0.iter().find_map(|(base, bytes)| {
            let off = usize::try_from(address.checked_sub(*base)?).ok()?;
            (off < bytes.len()).then(|| &bytes[off..])
        })
    }
}

/// A table with this signature, revision, and body, and with a correct length and checksum.
pub fn table(signature: &[u8; 4], revision: u8, body: &[u8]) -> Vec<u8> {
    let mut t = Vec::new();
    t.extend_from_slice(signature);
    t.extend_from_slice(&u32::try_from(36 + body.len()).unwrap().to_le_bytes());
    t.extend_from_slice(&[revision, 0]);
    t.extend_from_slice(b"HVTESTHVTABLE ");
    t.extend_from_slice(&1u32.to_le_bytes());
    t.extend_from_slice(b"HVCR");
    t.extend_from_slice(&2u32.to_le_bytes());
    t.extend_from_slice(body);
    fix_checksum(&mut t, 9);
    t
}

/// Sets `t[at]` so that `t` sums to zero.
pub fn fix_checksum(t: &mut [u8], at: usize) {
    t[at] = 0;
    t[at] = t
        .iter()
        .fold(0u8, |sum, b| sum.wrapping_add(*b))
        .wrapping_neg();
}
