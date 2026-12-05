// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;

use super::checks;
use crate::acpi::tests::{NVS_REGION, TABLES_REGION, firmware, fixtures, machine, poke};
use crate::predict::{Prediction, Verdict};
use crate::sys;
use crate::testing::{ctx, scratch};

/// A table that hv's boot lookup refuses gives hv's line, and the area predicts no check after it.
#[test]
fn refuses_the_tables_as_hv_does() {
    let dir = scratch("predict-acpi-tables");
    machine(&dir, "q35");
    firmware(&dir, "q35", &[TABLES_REGION, NVS_REGION]);
    let mut madt = fs::read(fixtures("q35").join("APIC.dat")).unwrap();
    madt[9] ^= 1;
    poke(&dir, 0x7fb7_8000, &madt);
    let line = "hv refuses to start: the firmware's ACPI tables: Checksum";
    let expected = [
        Prediction::refuse("acpi-tables", line.to_owned()),
        Prediction::unknown("acpi-sleep", "hv stops before this check"),
    ];
    assert_eq!(checks(&ctx(&dir)).unwrap(), expected);
    fs::remove_dir_all(dir).unwrap();
}

/// Without the ACPI regions, or the RSDP's address, the probe can't tell, and says why.
#[test]
fn says_why_it_cant_tell() {
    let missing = [
        (
            "/dev/mem",
            "the probe read no ACPI regions: failed to open /dev/mem",
        ),
        (
            "/sys/firmware/efi/systab",
            "UEFI's configuration table has no ACPI 2.0 RSDP",
        ),
    ];
    for (path, why) in missing {
        let dir = scratch("predict-acpi-unknown");
        machine(&dir, "q35");
        firmware(&dir, "q35", &[TABLES_REGION, NVS_REGION]);
        fs::remove_file(sys::path(&dir.join("root"), path)).unwrap();
        for prediction in checks(&ctx(&dir)).unwrap() {
            assert_eq!(prediction.verdict, Verdict::Unknown);
            assert!(prediction.detail.unwrap().starts_with(why), "{path}");
        }
        fs::remove_dir_all(dir).unwrap();
    }
}
