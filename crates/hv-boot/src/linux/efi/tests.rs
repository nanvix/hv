// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::format;
use std::string::String;
use std::vec;
use std::vec::Vec;

use super::{
    ACPI_20_TABLE_GUID, CONFIG, CONFIG_END, CONFIG_ENTRY, FW_VENDOR, Guid, NR_TABLES,
    SMBIOS_TABLE_GUID, SMBIOS3_TABLE_GUID, TABLES, Tables, VENDOR, write_systab,
};
use crate::bytes::{read_u32, read_u64};

const BASE: u64 = 0x7f00_0000;

/// The GUID in its usual text form.
fn text(g: Guid) -> String {
    let b = [g.lo.to_le_bytes(), g.hi.to_le_bytes()].concat();
    let tail: String = b[10..].iter().map(|x| format!("{x:02x}")).collect();
    format!(
        "{:08x}-{:04x}-{:04x}-{:02x}{:02x}-{tail}",
        u32::from_le_bytes(b[0..4].try_into().unwrap()),
        u16::from_le_bytes(b[4..6].try_into().unwrap()),
        u16::from_le_bytes(b[6..8].try_into().unwrap()),
        b[8],
        b[9],
    )
}

/// The system table at [`BASE`] for `tables`.
fn systab(tables: Tables) -> Vec<u8> {
    let mut b = vec![0; CONFIG_END + 8];
    write_systab(&mut b, BASE, tables);
    assert!(b[CONFIG_END..].iter().all(|&x| x == 0));
    b
}

/// The configuration table's entries: their GUIDs and addresses.
fn config(b: &[u8]) -> Vec<(String, u64)> {
    let n = read_u64(b, NR_TABLES) as usize;
    (0..n)
        .map(|k| CONFIG + k * CONFIG_ENTRY)
        .map(|at| {
            let guid = Guid {
                lo: read_u64(b, at),
                hi: read_u64(b, at + 8),
            };
            (text(guid), read_u64(b, at + 16))
        })
        .collect()
}

#[test]
fn has_the_guids_of_the_specifications() {
    assert_eq!(
        text(ACPI_20_TABLE_GUID),
        "8868e871-e4f1-11d3-bc22-0080c73c8881"
    );
    assert_eq!(
        text(SMBIOS3_TABLE_GUID),
        "f2fd1544-9794-4a2c-992e-e5bbcf20e394"
    );
    assert_eq!(
        text(SMBIOS_TABLE_GUID),
        "eb9d2d31-2d88-11d3-9a16-0090273fc14d"
    );
}

#[test]
fn writes_a_system_table_without_services() {
    let t = Tables {
        acpi_rsdp: 0x7f01_0000,
        smbios3: 0x7e00_0000,
        smbios: 0x000f_0000,
    };
    let b = systab(t);
    assert_eq!(&b[0..8], b"IBI SYST");
    assert_eq!(read_u32(&b, 8), (2 << 16) | 100);
    assert_eq!(read_u32(&b, 12), 0x78);
    assert_eq!(read_u64(&b, FW_VENDOR), BASE + 0x78);
    assert_eq!(&b[VENDOR..VENDOR + 6], [b'h', 0, b'v', 0, 0, 0]);
    assert_eq!(read_u64(&b, TABLES), BASE + 0x80);
    // The header's CRC, the vendor's revision, the consoles, and the services stay 0.
    assert!(b[16..24].iter().chain(&b[32..NR_TABLES]).all(|&x| x == 0));
    assert_eq!(
        config(&b),
        [
            (text(ACPI_20_TABLE_GUID), t.acpi_rsdp),
            (text(SMBIOS3_TABLE_GUID), t.smbios3),
            (text(SMBIOS_TABLE_GUID), t.smbios),
        ]
    );
}

#[test]
fn lists_only_the_smbios_entry_points_the_firmware_has() {
    let rsdp = 0x7f01_0000;
    for (smbios3, smbios) in [(0, 0xf_0000), (0x7e00_0000, 0), (0, 0)] {
        let t = Tables {
            acpi_rsdp: rsdp,
            smbios3,
            smbios,
        };
        let mut expected = vec![(text(ACPI_20_TABLE_GUID), rsdp)];
        if smbios3 != 0 {
            expected.push((text(SMBIOS3_TABLE_GUID), smbios3));
        }
        if smbios != 0 {
            expected.push((text(SMBIOS_TABLE_GUID), smbios));
        }
        assert_eq!(config(&systab(t)), expected);
    }
}
