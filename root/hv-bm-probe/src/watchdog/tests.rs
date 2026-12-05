// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;
use std::path::Path;

use serde_json::{Value, json};

use super::{PCI, WATCHDOGS, collect};
use crate::testing::{ctx, file, json, scratch};

/// An Intel SMBus controller at 00:1f.4 whose configuration space has TCOBASE at I/O port 0x400 and
/// TCOCTL's enable bit where the controller holds the TCO timer. Linux's i2c-i801 lists the timer
/// under it if `holds_tco`; otherwise, as on ICH9, those bytes are other registers.
fn smbus(dir: &Path, holds_tco: bool) {
    let device = format!("/root{PCI}/0000:00:1f.4");
    if holds_tco {
        file(
            dir,
            &format!("{device}/iTCO_wdt/modalias"),
            "platform:iTCO_wdt\n",
        );
    }
    file(dir, &format!("{device}/vendor"), "0x8086\n");
    file(dir, &format!("{device}/class"), "0x0c0500\n");
    let mut config = vec![0; 256];
    config[0x50..0x54].copy_from_slice(&0x401u32.to_le_bytes());
    config[0x54..0x58].copy_from_slice(&0x100u32.to_le_bytes());
    file(dir, &format!("{device}/config"), config);
    // Another vendor's controller of the same class comes first, and doesn't count.
    let other = format!("/root{PCI}/0000:00:01.0");
    file(dir, &format!("{other}/vendor"), "0x1022\n");
    file(dir, &format!("{other}/class"), "0x0c0500\n");
}

#[test]
fn records_the_tco_watchdog_that_linux_registered() {
    let dir = scratch("watchdog-tco");
    smbus(&dir, true);
    let watchdog = format!("/root{WATCHDOGS}/watchdog0");
    file(&dir, &format!("{watchdog}/identity"), "iTCO_wdt\n");
    file(&dir, &format!("{watchdog}/state"), "inactive\n");
    file(&dir, &format!("{watchdog}/timeout"), "30\n");
    let log = "6,812,4021,-;iTCO_wdt iTCO_wdt.1.auto: Found a Intel PCH TCO device (Version=6, \
               TCOBASE=0x0400)\n SUBSYSTEM=platform\n6,813,4022,-;iTCO_wdt iTCO_wdt.1.auto: \
               initialized. heartbeat=30 sec (nowayout=0)\n6,814,4100,-;e1000e: link up\n";
    file(&dir, "/root/dev/kmsg", log);
    collect(&ctx(&dir)).unwrap();
    let record = json(&dir, "watchdog.json");
    let attributes = json!({"identity": "iTCO_wdt", "state": "inactive", "timeout": "30"});
    assert_eq!(record["devices"], json!({ "watchdog0": attributes }));
    let tco = json!({"device": "0000:00:1f.4", "tcobase": "0x401", "tcoctl": "0x100"});
    assert_eq!(record["tco"], tco);
    assert_eq!(record["no_reboot_locked"], json!(false));
    assert_eq!(record["log"].as_array().map(Vec::len), Some(2));
    assert_eq!(record["wdat"], json!(false));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn says_when_firmware_locked_no_reboot() {
    let dir = scratch("watchdog-locked");
    let log = "6,812,4021,-;iTCO_wdt iTCO_wdt.1.auto: unable to reset NO_REBOOT flag, device \
               disabled by hardware/BIOS\n";
    file(&dir, "/root/dev/kmsg", log);
    file(&dir, "/root/sys/firmware/acpi/tables/WDAT", [0]);
    collect(&ctx(&dir)).unwrap();
    let record = json(&dir, "watchdog.json");
    assert_eq!(record["no_reboot_locked"], json!(true));
    assert_eq!(
        (&record["devices"], &record["wdat"]),
        (&json!({}), &json!(true))
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn says_nothing_of_no_reboot_without_a_tco_driver() {
    let dir = scratch("watchdog-none");
    // An Intel SMBus controller that doesn't hold the TCO timer: its bytes aren't TCO registers.
    smbus(&dir, false);
    collect(&ctx(&dir)).unwrap();
    let record = json(&dir, "watchdog.json");
    assert_eq!(
        (&record["no_reboot_locked"], &record["tco"]),
        (&Value::Null, &Value::Null)
    );
    assert_eq!(record["log"], json!([]));
    fs::remove_dir_all(dir).unwrap();
}
