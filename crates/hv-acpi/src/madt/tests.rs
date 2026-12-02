// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::testing::table;

fn madt(entries: &[&[u8]]) -> Vec<u8> {
    let mut body = [0xfee0_0000u32.to_le_bytes(), PCAT_COMPAT.to_le_bytes()].concat();
    for e in entries {
        body.extend_from_slice(e);
    }
    table(b"APIC", 5, &body)
}

#[test]
fn decodes_each_structure_type() {
    let bytes = madt(&[
        &[0, 8, 1, 2, 1, 0, 0, 0],
        &[1, 12, 3, 0, 0, 0, 0xc0, 0xfe, 0x10, 0, 0, 0],
        &[5, 12, 0, 0, 0, 0, 0xe0, 0xfe, 0, 0, 0, 0],
        &[9, 16, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0],
        &[0x10, 4, 0xaa, 0xbb],
    ]);
    let m = Madt::parse(&bytes).unwrap();
    assert_eq!(
        (m.local_apic_address(), m.flags()),
        (0xfee0_0000, PCAT_COMPAT)
    );
    let lapic = MadtEntry::LocalApic {
        processor_uid: 1,
        apic_id: 2,
        flags: ENABLED,
    };
    let ioapic = MadtEntry::IoApic {
        id: 3,
        address: 0xfec0_0000,
        gsi_base: 0x10,
    };
    let address = MadtEntry::LocalApicAddressOverride {
        local_apic_address: 0xfee0_0000,
    };
    let x2apic = MadtEntry::LocalX2Apic {
        x2apic_id: 0x100,
        flags: ENABLED,
        processor_uid: 7,
    };
    let other = MadtEntry::Other { kind: 0x10 };
    assert_eq!(
        m.entries().collect::<Vec<_>>(),
        [lapic, ioapic, address, x2apic, other]
    );
}

#[test]
fn rejects_malformed_structures() {
    let short_lapic: &[u8] = &[0, 6, 1, 2, 1, 0];
    let shorter_than_header: &[u8] = &[0x10, 1];
    let past_end: &[u8] = &[0, 9, 1, 2, 1, 0, 0, 0];
    for entry in [short_lapic, shorter_than_header, past_end] {
        assert_eq!(Madt::parse(&madt(&[entry])).err(), Some(Error::Entry));
    }
    // Checked against its own length field, not the bytes left in the table.
    let short_then_valid: &[&[u8]] = &[short_lapic, &[0, 8, 1, 3, 1, 0, 0, 0]];
    assert_eq!(
        Madt::parse(&madt(short_then_valid)).err(),
        Some(Error::Entry)
    );
}
