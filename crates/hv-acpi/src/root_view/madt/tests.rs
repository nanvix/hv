use super::*;
use crate::madt::{ENABLED, Madt, MadtEntry, PCAT_COMPAT};
use crate::testing::{fix_checksum, table};

fn madt(entries: &[&[u8]]) -> Vec<u8> {
    let mut body = [0xfee0_0000u32.to_le_bytes(), PCAT_COMPAT.to_le_bytes()].concat();
    entries.iter().for_each(|e| body.extend_from_slice(e));
    table(b"APIC", 5, &body)
}

fn lapic(uid: u8, apic_id: u8) -> Vec<u8> {
    [&[0, 8, uid, apic_id][..], &ENABLED.to_le_bytes()].concat()
}

fn x2apic(x2apic_id: u32, uid: u32) -> Vec<u8> {
    let fields = [x2apic_id, ENABLED, uid].map(u32::to_le_bytes).concat();
    [&[9, 16, 0, 0][..], &fields].concat()
}

const IOAPIC: [u8; 12] = [1, 12, 0, 0, 0, 0, 0xc0, 0xfe, 0, 0, 0, 0];

const LAPIC_NMI: [u8; 6] = [4, 6, 0xff, 0, 0, 1];

#[test]
fn hides_the_processors_that_arent_root_vcpus() {
    let bytes = madt(&[
        &lapic(0, 0),
        &lapic(1, 1),
        &IOAPIC,
        &lapic(2, 2),
        &lapic(3, 3),
        &x2apic(0x100, 4),
        &x2apic(0x101, 5),
        &LAPIC_NMI,
    ]);
    let mut out = [0xcc; 256];
    let n = copy_madt(&bytes, &[0x101, 2, 0], &mut out, 16).unwrap();
    assert!(out[..16].iter().chain(&out[16 + n..]).all(|&b| b == 0xcc));
    let orig = Madt::parse(&bytes).unwrap();
    let copy = Madt::parse(&out[16..16 + n]).unwrap();
    let (h, c) = (orig.header(), copy.header());
    assert_eq!(
        (c.revision, c.oem_id, c.oem_table_id, c.length),
        (
            h.revision,
            h.oem_id,
            h.oem_table_id,
            u32::try_from(n).unwrap()
        )
    );
    assert_eq!(
        (copy.local_apic_address(), copy.flags()),
        (orig.local_apic_address(), orig.flags())
    );
    let hidden = |e: &MadtEntry| {
        matches!(
            e,
            MadtEntry::LocalApic { apic_id: 1 | 3, .. }
                | MadtEntry::LocalX2Apic {
                    x2apic_id: 0x100,
                    ..
                }
        )
    };
    let visible: Vec<_> = orig.entries().filter(|e| !hidden(e)).collect();
    assert_eq!(visible.len(), 5);
    assert_eq!(copy.entries().collect::<Vec<_>>(), visible);
}

#[test]
fn copies_the_whole_table_when_every_processor_is_a_root_vcpu() {
    let bytes = madt(&[&lapic(0, 0), &x2apic(0x100, 1), &IOAPIC]);
    let mut out = vec![0; bytes.len()];
    assert_eq!(copy_madt(&bytes, &[0, 0x100], &mut out, 0), Ok(bytes.len()));
    assert_eq!(out, bytes);
}

#[test]
fn leaves_memory_alone_when_it_fails() {
    let bytes = madt(&[&lapic(0, 0), &IOAPIC]);
    let mut out = vec![0xcc; bytes.len() + 3];
    assert_eq!(copy_madt(&bytes, &[0], &mut out, 4), Err(Error::Space));
    let mut short_lapic = bytes.clone();
    short_lapic[45] = 7;
    fix_checksum(&mut short_lapic, 9);
    assert_eq!(
        copy_madt(&short_lapic, &[0], &mut out, 0),
        Err(Error::Entry)
    );
    short_lapic[9] ^= 1;
    assert_eq!(
        copy_madt(&short_lapic, &[0], &mut out, 0),
        Err(Error::Checksum)
    );
    assert!(out.iter().all(|&b| b == 0xcc));
}
