// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

fn parse(bytes: &[u8]) -> Option<Vec<DeviceEntry>> {
    let end = bytes.len();
    validate(bytes, 0, end).then(|| DeviceEntries::new(bytes, 0, end).collect())
}

/// An `ACPI_HID` entry for DeviceID 00:14.0, with SysMgt 11b, and a string UID `uid` that claims
/// `len` bytes.
fn acpi_hid(uid: &[u8], len: u8) -> Vec<u8> {
    [
        &[ACPI_HID, 0xa0, 0, 0x30][..],
        b"AMDI0040",
        &[0; 8],
        &[2, len],
        uid,
    ]
    .concat()
}

#[test]
fn entries_of_each_length() {
    let uid = b"\\_SB.FUR0";
    let bytes = [
        &[SELECT, 0x08, 0, 0x10][..],
        &[START_OF_RANGE, 0, 0x01, 0],
        &[END_OF_RANGE, 0xff, 0x01, 0],
        // 02:02.0's requests carry 02:01.0's DeviceID.
        &[ALIAS_SELECT, 0x10, 0x02, 0, 0, 0x08, 0x02, 0],
        // I/O APIC 21h (variety 1) as 00:14.0.
        &[SPECIAL, 0, 0, 0xd7, 0x21, 0xa0, 0, 1],
        &acpi_hid(uid, 9),
        // A reserved type: hv knows its length, and leaves its meaning to the caller.
        &[0x05, 0, 0, 0],
    ]
    .concat();
    let entry = |kind, device_id, setting, extra| DeviceEntry {
        kind,
        device_id,
        setting,
        extra,
    };
    assert_eq!(
        parse(&bytes).unwrap(),
        [
            entry(SELECT, 0x0008, 0x10, 0),
            entry(START_OF_RANGE, 0x0100, 0, 0),
            entry(END_OF_RANGE, 0x01ff, 0, 0),
            entry(ALIAS_SELECT, 0x0210, 0, 0x0002_0800),
            entry(SPECIAL, 0, 0xd7, 0x0100_a021),
            entry(ACPI_HID, 0x00a0, 0x30, 0),
            entry(0x05, 0, 0, 0),
        ]
    );
    assert_eq!(parse(&acpi_hid(&[], 0)).unwrap().len(), 1);
    assert_eq!(parse(&[]), Some(vec![]));
}

#[test]
fn rejects_entries_of_unknown_or_overrunning_length() {
    let rejected = [
        // Variable-length types other than ACPI_HID.
        vec![0x80, 0, 0, 0],
        vec![0xff, 0, 0, 0, 0, 0, 0, 0],
        // Part of a 4-byte and of an 8-byte entry.
        vec![SELECT, 0, 0],
        vec![ALIAS_SELECT, 0, 0, 0, 0, 0],
        // An ACPI_HID entry whose UID runs past the end, and one without all its fields.
        acpi_hid(b"\\_SB", 5),
        acpi_hid(&[], 0)[..21].to_vec(),
    ];
    for bytes in rejected {
        assert_eq!(parse(&bytes), None, "{bytes:x?}");
    }
}
