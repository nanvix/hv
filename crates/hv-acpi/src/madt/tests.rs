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
        &[2, 10, 0, 9, 9, 0, 0, 0, 0x0d, 0],
        &[3, 8, 5, 0, 0x20, 0, 0, 0],
        &[4, 6, 0xff, 5, 0, 1],
        &[5, 12, 0, 0, 0, 0, 0xe0, 0xfe, 0, 0, 0, 0],
        &[9, 16, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0],
        &[10, 12, 5, 0, 0xff, 0xff, 0xff, 0xff, 1, 0, 0, 0],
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
    let iso = MadtEntry::InterruptSourceOverride {
        bus: 0,
        source: 9,
        gsi: 9,
        inti_flags: 0x0d,
    };
    let nmi = MadtEntry::NmiSource {
        inti_flags: 5,
        gsi: 0x20,
    };
    let lapic_nmi = MadtEntry::LocalApicNmi {
        processor_uid: 0xff,
        inti_flags: 5,
        lint: 1,
    };
    let address = MadtEntry::LocalApicAddressOverride {
        local_apic_address: 0xfee0_0000,
    };
    let x2apic = MadtEntry::LocalX2Apic {
        x2apic_id: 0x100,
        flags: ENABLED,
        processor_uid: 7,
    };
    let x2apic_nmi = MadtEntry::LocalX2ApicNmi {
        inti_flags: 5,
        processor_uid: u32::MAX,
        lint: 1,
    };
    let other = MadtEntry::Other { kind: 0x10 };
    let expected = [
        lapic, ioapic, iso, nmi, lapic_nmi, address, x2apic, x2apic_nmi, other,
    ];
    assert_eq!(m.entries().collect::<Vec<_>>(), expected);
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

/// The enabled processors' x2APIC IDs, from local APIC and x2APIC entries alike, as hv lists them,
/// and whether an entry describes a processor that can be turned on later.
#[test]
fn tells_the_enabled_processors_from_those_that_come_later() {
    let local = |apic_id, flags| MadtEntry::LocalApic {
        processor_uid: 0,
        apic_id,
        flags,
    };
    let x2 = |x2apic_id, flags| MadtEntry::LocalX2Apic {
        x2apic_id,
        flags,
        processor_uid: 0,
    };
    assert_eq!(local(3, ENABLED).enabled_processor(), Some(3));
    assert_eq!(local(3, ONLINE_CAPABLE).enabled_processor(), None);
    assert_eq!(local(0xff, ENABLED).enabled_processor(), None);
    assert_eq!(x2(0x105, ENABLED).enabled_processor(), Some(0x105));
    assert_eq!(x2(u32::MAX, ENABLED).enabled_processor(), None);
    assert_eq!(MadtEntry::Other { kind: 0x7f }.enabled_processor(), None);
    // The bit is reserved in an enabled processor's entry, and says nothing there.
    for entry in [local(3, 0), local(3, ENABLED), local(3, 3), x2(0x105, 0)] {
        assert!(!entry.comes_later());
    }
    for entry in [local(3, 2), local(0xff, 2), x2(0x105, 2), x2(u32::MAX, 2)] {
        assert!(entry.comes_later());
    }
}
