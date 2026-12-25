// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;

use serde_json::json;

use super::collect;
use crate::acpi::tests::{
    MADT, NVS_REGION, TABLES_REGION, firmware, fixtures, machine, poke, vouch,
};
use crate::testing::{ctx, file, json, scratch};

/// predict.json lists hv's checks in hv's order: each that an area predicts, with hv's line where
/// hv refuses, and every other `unknown`, with why. predict.txt gives each one's verdict and line.
#[test]
fn lists_hvs_checks_in_hvs_order() {
    let dir = scratch("predict");
    machine(&dir, "q35");
    firmware(&dir, "q35", &[TABLES_REGION, NVS_REGION]);
    vouch(&dir, MADT);
    // PM1_CNT_LEN 1, where hv reads the FADT.
    let mut fadt = fs::read(fixtures("q35").join("FACP.dat")).unwrap();
    fadt[89] = 1;
    fadt[9] = 0;
    fadt[9] = (fadt.iter().fold(0u8, |sum, b| sum.wrapping_add(*b))).wrapping_neg();
    poke(&dir, 0x7fb7_9000, &fadt);
    // One CPU, whose CPUID reads as zeros: it has its own controls of IA32_SPEC_CTRL.
    file(&dir, "/root/sys/devices/system/cpu/online", "0\n");
    collect(&ctx(&dir)).unwrap();
    let predict = json(&dir, "predict.json");
    let checks = predict["checks"].as_array().unwrap();
    let detail = "the MADT and the FADT are listed, the HPET listed, the DMAR not listed, the IVRS \
                  not listed, the MCFG listed, and the WSMT listed";
    let tables = json!({
        "id": "acpi-tables", "verdict": "pass", "stops": true, "message": null, "detail": detail,
    });
    let line = "hv refuses to start: PM1_CNT_LEN is 1";
    let sleep = json!({
        "id": "acpi-sleep", "verdict": "refuse", "stops": true, "message": line, "detail": null,
    });
    let smt = json!({
        "id": "survey-smt", "verdict": "refuse", "stops": false, "detail": null,
        "message": "CPUID doesn't give the SMT level: only the bootstrap processor runs a root vCPU",
    });
    assert_eq!(
        (checks.len(), &checks[4], &checks[6], &checks[14]),
        (28, &tables, &smt, &sleep)
    );
    let stopped = (&checks[25]["id"], &checks[25]["detail"]);
    assert_eq!(
        stopped,
        (
            &json!("acpi-root-view"),
            &json!("hv stops before this check")
        )
    );
    let replayed = (&checks[0]["id"], &checks[0]["detail"]);
    assert_eq!(replayed, (&json!("bootinfo"), &json!("the replay decides")));
    let x2apic = json!({
        "id": "x2apic", "verdict": "refuse", "stops": true, "detail": null,
        "message": "the processor has no x2APIC",
    });
    let behind = [&checks[26], &checks[27]].map(|check| json!([check["id"], check["detail"]]));
    let stopped = ["locks-smrr-cpus", "mitigations"];
    let stopped = stopped.map(|id| json!([id, "hv stops before this check"]));
    assert_eq!((&checks[16], &behind), (&x2apic, &stopped));
    let children = (
        &predict["children_on_every_cpu"],
        &predict["cpus_without_children"],
    );
    assert_eq!(children, (&json!(true), &json!([])));
    let text = fs::read_to_string(dir.join("out/predict.txt")).unwrap();
    let lines: Vec<_> = text.lines().collect();
    assert_eq!(
        (lines.len(), lines[0], lines[4]),
        (28, "bootinfo unknown", "acpi-tables pass")
    );
    assert_eq!(lines[14], format!("acpi-sleep refuse {line}"));
    fs::remove_dir_all(dir).unwrap();
}

/// An area that fails leaves its checks `unknown`, with why, and the collector fails once it has
/// written the predictions.
#[test]
fn writes_the_predictions_when_an_area_fails() {
    let dir = scratch("predict-failed");
    file(
        &dir.join("root"),
        "/sys/firmware/efi/systab",
        "ACPI20=nowhere\n",
    );
    let error = format!("{:#}", collect(&ctx(&dir)).unwrap_err());
    let why = "the probe's acpi predictions failed: /sys/firmware/efi/systab's ACPI20 isn't";
    assert!(error.starts_with(why), "{error}");
    let checks = json(&dir, "predict.json")["checks"].clone();
    for check in [&checks[4], &checks[14]] {
        assert_eq!(check["verdict"], "unknown");
        assert!(check["detail"].as_str().unwrap().starts_with(why));
    }
    fs::remove_dir_all(dir).unwrap();
}
