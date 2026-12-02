use super::*;
use crate::rsdt::Rsdt;
use crate::testing::{fix_checksum, table as build};
use crate::xsdt::Xsdt;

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

const MADT_COPY: u64 = 0x9000;

/// A FACP, a MADT, a DMAR, and an HPET table, and the addresses where they are.
fn tables() -> (Vec<(u64, Vec<u8>)>, [u64; 4]) {
    let addresses = [0x1000, 0x2000, 0x3000, 0x4000];
    let tables = [b"FACP", b"APIC", b"DMAR", b"HPET"]
        .into_iter()
        .zip(addresses)
        .map(|(signature, address)| (address, build(signature, 1, &[0; 8])))
        .collect();
    (tables, addresses)
}

#[test]
fn xsdt_copy_hides_the_dmar_and_lists_the_madt_copy() {
    let (mut tables, addresses) = tables();
    let entries: Vec<u8> = addresses.iter().flat_map(|a| a.to_le_bytes()).collect();
    let xsdt = build(b"XSDT", 1, &entries);
    tables.push((0x5000, xsdt.clone()));
    let mut out = vec![0xcc; 8 + xsdt.len()];
    let n = copy_root(&Memory(tables), 0x5000, true, MADT_COPY, &mut out, 8).unwrap();
    assert!(out[..8].iter().all(|&b| b == 0xcc));
    let (orig, copy) = (
        Xsdt::parse(&xsdt).unwrap(),
        Xsdt::parse(&out[8..8 + n]).unwrap(),
    );
    assert_eq!(
        copy.entries().collect::<Vec<_>>(),
        [0x1000, MADT_COPY, 0x4000]
    );
    let (h, c) = (orig.header(), copy.header());
    assert_eq!(
        (c.revision, c.oem_id, c.oem_table_id, c.creator_id),
        (h.revision, h.oem_id, h.oem_table_id, h.creator_id)
    );
}

#[test]
fn rsdt_copy_drops_a_trailing_partial_entry() {
    let (mut tables, addresses) = tables();
    let mut entries: Vec<u8> = addresses
        .iter()
        .flat_map(|&a| u32::try_from(a).unwrap().to_le_bytes())
        .collect();
    entries.extend_from_slice(&[0xee, 0xee]);
    tables.push((0x5000, build(b"RSDT", 1, &entries)));
    let mut out = vec![0; 64];
    let n = copy_root(&Memory(tables), 0x5000, false, MADT_COPY, &mut out, 0).unwrap();
    assert_eq!(n, 36 + 3 * 4);
    assert_eq!(
        Rsdt::parse(&out[..n])
            .unwrap()
            .entries()
            .collect::<Vec<_>>(),
        [0x1000, MADT_COPY, 0x4000]
    );
}

#[test]
fn root_copy_fails_on_an_invalid_table_or_too_little_memory() {
    let (mut tables, addresses) = tables();
    let entries = [addresses[0], 0x8000].map(u64::to_le_bytes).concat();
    tables.push((0x5000, build(b"XSDT", 1, &entries)));
    tables.push((0x6000, build(b"XSDT", 1, &addresses[0].to_le_bytes())));
    let memory = Memory(tables);
    let mut out = vec![0; 64];
    let copy = |root, wide, out: &mut [u8]| copy_root(&memory, root, wide, MADT_COPY, out, 0);
    assert_eq!(copy(0x5000, true, &mut out), Err(Error::Address));
    assert_eq!(copy(0x6000, false, &mut out), Err(Error::Signature));
    assert_eq!(copy(0x6000, true, &mut out[..43]), Err(Error::Space));
    assert_eq!(copy(0x6000, true, &mut out[..44]), Ok(44));
}
