// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;

use serde_json::json;

use super::{SECURE_BOOT, collect};
use crate::testing::{ctx, file, json, scratch};

#[test]
fn records_the_firmware_but_not_the_machine() {
    let dir = scratch("firmware");
    let root = dir.join("root");
    file(&root, "/sys/class/dmi/id/bios_vendor", "EDK II\n");
    file(&root, "/sys/class/dmi/id/bios_version", "0.0.0\n");
    file(&root, "/sys/class/dmi/id/bios_date", "02/06/2015\n");
    file(
        &root,
        "/sys/class/dmi/id/product_serial",
        "a serial number\n",
    );
    file(&root, SECURE_BOOT, [6, 0, 0, 0, 1]);
    file(&root, "/sys/class/tpm/tpm0/tpm_version_major", "2\n");
    collect(&ctx(&dir)).unwrap();
    let expected = json!({
        "format": 1,
        "bios": {"vendor": "EDK II", "version": "0.0.0", "date": "02/06/2015"},
        "uefi": true,
        "secure_boot": true,
        "tpm": "2",
    });
    assert_eq!(json(&dir, "firmware.json"), expected);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn records_what_the_machine_lacks_as_null() {
    let dir = scratch("firmware-none");
    file(&dir, "/root/sys/class/tpm/tpm0/dev", "250:0\n");
    collect(&ctx(&dir)).unwrap();
    let expected = json!({
        "format": 1, "bios": {}, "uefi": false, "secure_boot": null, "tpm": "unknown",
    });
    assert_eq!(json(&dir, "firmware.json"), expected);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn fails_on_a_record_that_it_cant_read() {
    let dir = scratch("firmware-error");
    file(&dir, "/root/sys/class/dmi/id/bios_vendor/x", "");
    let error = format!("{:#}", collect(&ctx(&dir)).unwrap_err());
    assert!(
        error.starts_with("failed to read /sys/class/dmi/id/bios_vendor: "),
        "{error}"
    );
    file(&dir, &format!("/root{SECURE_BOOT}"), [6, 0, 0, 0]);
    fs::remove_dir_all(dir.join("root/sys/class/dmi")).unwrap();
    let error = format!("{:#}", collect(&ctx(&dir)).unwrap_err());
    assert!(error.ends_with("holds 4 bytes, not 5"), "{error}");
    assert!(!dir.join("out/firmware.json").exists());
    fs::remove_dir_all(dir).unwrap();
}
