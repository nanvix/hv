use super::*;
use crate::testing::{fix_checksum, table as build};

/// Tables at their physical addresses, each in an ACPI region of its own.
struct Memory(Vec<(u64, Vec<u8>)>);

impl AcpiMemory for Memory {
    fn bytes_at(&self, address: u64) -> Option<&[u8]> {
        self.0.iter().find_map(|(base, bytes)| {
            let off = usize::try_from(address.checked_sub(*base)?).ok()?;
            (off < bytes.len()).then(|| &bytes[off..])
        })
    }
}

#[test]
fn finds_a_table_anywhere_in_a_region() {
    let ssdt = build(b"SSDT", 1, &[0; 8]);
    let region = [&[0xaa; 16][..], &ssdt, &[0xbb; 5]].concat();
    let memory = Memory(vec![(0x1000, region)]);
    assert_eq!(table(&memory, 0x1010), Ok(&ssdt[..]));
}

#[test]
fn rejects_tables_that_leave_their_region_or_dont_sum_to_zero() {
    let ssdt = build(b"SSDT", 1, &[0; 8]);
    let mut long = ssdt.clone();
    long[4] += 1;
    fix_checksum(&mut long, 9);
    let mut short = ssdt.clone();
    short[4] = 35;
    fix_checksum(&mut short, 9);
    let mut corrupt = ssdt.clone();
    corrupt[40] = 1;
    let memory = Memory(vec![
        (0x1000, ssdt.clone()),
        (0x2000, long),
        (0x3000, short),
        (0x4000, corrupt),
    ]);
    assert_eq!(table(&memory, 0x5000), Err(Error::Address));
    assert_eq!(table(&memory, 0x1000 + 16), Err(Error::Truncated));
    assert_eq!(table(&memory, 0x2000), Err(Error::Truncated));
    assert_eq!(table(&memory, 0x3000), Err(Error::Length));
    assert_eq!(table(&memory, 0x4000), Err(Error::Checksum));
}
