// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;

use super::checks;
use crate::acpi::tests::{
    NVS_REGION, TABLES_REGION, firmware, fixtures, machine, poke, rsdp_to, sdt,
};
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

/// A root table that lists more bytes of tables than the probe lets hv's lookup check leaves the
/// checks unknown, rather than keeping the probe busy.
#[test]
fn leaves_an_endless_lookup_unknown() {
    let dir = scratch("predict-acpi-budget");
    machine(&dir, "q35");
    let large = (0x8000_0000, 0x8010_1000, "ACPI Tables");
    firmware(&dir, "q35", &[TABLES_REGION, NVS_REGION, large]);
    // A header that claims 1 MiB, which an XSDT lists 65 times.
    poke(
        &dir,
        0x8000_0000,
        &[&b"SSDT"[..], &(1u32 << 20).to_le_bytes()].concat(),
    );
    let entries: Vec<u8> = (0..65).flat_map(|_| 0x8000_0000u64.to_le_bytes()).collect();
    poke(&dir, 0x7fb7_a800, &sdt(b"XSDT", &entries));
    poke(&dir, 0x7fb7_e014, &rsdp_to(0x7fb7_a800));
    for prediction in checks(&ctx(&dir)).unwrap() {
        assert_eq!(prediction.verdict, Verdict::Unknown);
        let detail = prediction.detail.unwrap();
        assert!(detail.ends_with("more than the probe checks"), "{detail}");
    }
    fs::remove_dir_all(dir).unwrap();
}
