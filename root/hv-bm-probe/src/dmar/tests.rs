// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;
use std::path::Path;

use serde_json::{Value, json};

use super::{IOMMUS, collect};
use crate::testing::{ctx, file, json, scratch};

/// Where Linux lists the DMAR.
const DMAR: &str = "/root/sys/firmware/acpi/tables/DMAR";

/// QEMU's DMAR with `-device intel-iommu`: one unit at 0xfed90000 whose device scopes list every
/// device, and no RMRR (hv-acpi's fixtures, crates/hv-acpi/tests/fixtures/README.md).
fn qemu() -> Vec<u8> {
    let fixture = "../../crates/hv-acpi/tests/fixtures/q35-iommu/DMAR.dat";
    fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join(fixture)).unwrap()
}

/// A DMAR with a catch-all unit of two pages of registers, and an RMRR.
fn catch_all() -> Vec<u8> {
    let drhd = [
        &[0, 0, 16, 0, 1, 1, 0, 0][..],
        &0xfed9_1000u64.to_le_bytes(),
    ]
    .concat();
    let rmrr = [
        &[1, 0, 24, 0, 0, 0, 0, 0][..],
        &0x7c00_0000u64.to_le_bytes(),
        &0x7c7f_ffffu64.to_le_bytes(),
    ]
    .concat();
    let body = [&[38, 0][..], &[0; 10], &drhd, &rmrr].concat();
    let length = u32::try_from(36 + body.len()).unwrap().to_le_bytes();
    let header = [&b"DMAR"[..], &length, &[1, 0], &[0; 26]].concat();
    let mut table = [header, body].concat();
    table[9] = (table.iter().fold(0u8, |sum, b| sum.wrapping_add(*b))).wrapping_neg();
    table
}

/// Linux's driver lists the unit at `address` as `name`.
fn linux(dir: &Path, name: &str, address: &str) {
    let unit = format!("/root{IOMMUS}/{name}/intel-iommu");
    file(dir, &format!("{unit}/address"), format!("{address}\n"));
    file(dir, &format!("{unit}/version"), "1:0\n");
    file(dir, &format!("{unit}/cap"), "12008c22260286\n");
    file(dir, &format!("{unit}/ecap"), "f00f5e\n");
}

#[test]
fn records_the_units_with_the_registers_that_linux_read() {
    let dir = scratch("dmar-qemu");
    file(&dir, DMAR, qemu());
    linux(&dir, "dmar0", "fed90000");
    // An IOMMU of another vendor's has no intel-iommu directory.
    file(&dir, &format!("/root{IOMMUS}/ivhd0/name"), "ivhd0\n");
    collect(&ctx(&dir)).unwrap();
    let dmar = json(&dir, "dmar.json");
    let registers = json!({
        "name": "dmar0", "base": "0xfed90000", "version": "1:0", "cap": "0x12008c22260286",
        "ecap": "0xf00f5e"
    });
    let unit = json!({
        "segment": "0x0", "base": "0xfed90000", "size": "0x0", "flags": "0x0",
        "include_pci_all": false, "linux": registers
    });
    assert_eq!(
        (&dmar["present"], &dmar["error"]),
        (&json!(true), &Value::Null)
    );
    assert_eq!(
        (&dmar["haw"], &dmar["flags"]),
        (&json!("0x2f"), &json!("0x0"))
    );
    assert_eq!(dmar["units"], json!([unit]));
    assert_eq!(dmar["rmrrs"], json!([]));
    assert_eq!(dmar["linux"], json!([registers]));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn records_a_catch_all_unit_that_linux_doesnt_list_and_the_rmrrs() {
    let dir = scratch("dmar-catch-all");
    file(&dir, DMAR, catch_all());
    collect(&ctx(&dir)).unwrap();
    let dmar = json(&dir, "dmar.json");
    let unit = &dmar["units"][0];
    assert_eq!(
        (&unit["base"], &unit["size"]),
        (&json!("0xfed91000"), &json!("0x1"))
    );
    assert_eq!(unit["include_pci_all"], json!(true));
    assert_eq!(unit["linux"], Value::Null);
    let rmrr = json!({"segment": "0x0", "base": "0x7c000000", "limit": "0x7c7fffff"});
    assert_eq!(dmar["rmrrs"], json!([rmrr]));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn says_whether_the_firmware_lists_a_dmar_and_why_hv_acpi_rejects_it() {
    let dir = scratch("dmar-none");
    collect(&ctx(&dir)).unwrap();
    let dmar = json(&dir, "dmar.json");
    assert_eq!(
        (&dmar["present"], &dmar["units"]),
        (&json!(false), &json!([]))
    );
    let mut corrupt = qemu();
    corrupt[9] ^= 1;
    file(&dir, DMAR, corrupt);
    collect(&ctx(&dir)).unwrap();
    let dmar = json(&dir, "dmar.json");
    assert_eq!(
        (&dmar["present"], &dmar["error"]),
        (&json!(true), &json!("Checksum"))
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn fails_on_a_unit_that_linux_lists_without_its_registers() {
    let dir = scratch("dmar-partial");
    file(&dir, DMAR, qemu());
    let unit = format!("/root{IOMMUS}/dmar0/intel-iommu");
    file(&dir, &format!("{unit}/address"), "fed90000\n");
    let error = format!("{:#}", collect(&ctx(&dir)).unwrap_err());
    assert_eq!(
        error,
        format!("there's no {IOMMUS}/dmar0/intel-iommu/version")
    );
    let dmar = json(&dir, "dmar.json");
    assert_eq!(dmar["units"][0]["base"], json!("0xfed90000"));
    assert_eq!(dmar["linux"], json!([]));
    fs::remove_dir_all(dir).unwrap();
}
