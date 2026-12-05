// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;
use std::os::unix::fs::symlink;
use std::path::Path;

use serde_json::json;

use super::{NET, PCI, USB, collect, scrub};
use crate::testing::{ctx, file, json, scratch};

/// Points the link `link` under `dir/root` at `target`, as sysfs does.
fn link(dir: &Path, link: &str, target: &str) {
    let link = dir.join("root").join(link.trim_start_matches('/'));
    fs::create_dir_all(link.parent().unwrap()).unwrap();
    symlink(target, link).unwrap();
}

#[test]
fn records_the_devices_without_what_identifies_the_machine() {
    let dir = scratch("devices");
    let gpu = format!("/root{PCI}/0000:00:02.0");
    file(&dir, &format!("{gpu}/vendor"), "0x8086\n");
    file(&dir, &format!("{gpu}/class"), "0x030000\n");
    let unassigned = "0x0000000000000000 0x0000000000000000 0x0000000000000000\n";
    let bar2 = "0x0000004000000000 0x000000400fffffff 0x000000000014220c\n";
    file(
        &dir,
        &format!("{gpu}/resource"),
        [unassigned, unassigned, bar2].concat(),
    );
    link(
        &dir,
        &format!("{PCI}/0000:00:02.0/driver"),
        "../../../bus/pci/drivers/i915",
    );
    link(
        &dir,
        &format!("{PCI}/0000:00:02.0/iommu_group"),
        "../../../kernel/iommu_groups/0",
    );
    let mouse = format!("/root{USB}/1-2");
    file(&dir, &format!("{mouse}/idVendor"), "046d\n");
    file(&dir, &format!("{mouse}/product"), "USB Receiver\n");
    file(&dir, &format!("{mouse}/serial"), "0123456789AB\n");
    file(&dir, &format!("/root{USB}/1-2:1.0/bInterfaceClass"), "03\n");
    file(
        &dir,
        &format!("/root{NET}/enx001122334455/operstate"),
        "up\n",
    );
    link(
        &dir,
        &format!("{NET}/enx001122334455/device"),
        "../../../2-1:1.0",
    );
    file(&dir, &format!("/root{NET}/lo/operstate"), "unknown\n");
    // A record of an earlier run.
    file(&dir, "/out/devices/disks.json", "{}");
    collect(&ctx(&dir)).unwrap();
    let pci = json(&dir, "devices/pci.json")["devices"]["0000:00:02.0"].clone();
    let attributes = json!({"vendor": "0x8086", "class": "0x030000"});
    assert_eq!(pci["attributes"], attributes);
    assert_eq!(
        (&pci["driver"], &pci["iommu_group"]),
        (&json!("i915"), &json!("0"))
    );
    let bar = json!({
        "index": 2, "start": "0x0000004000000000", "end": "0x000000400fffffff",
        "flags": "0x000000000014220c",
    });
    assert_eq!(pci["resources"], json!([bar]));
    let usb = json(&dir, "devices/usb.json")["devices"].clone();
    let names = json!({"1-2": {"idVendor": "046d", "product": "USB Receiver"}});
    assert_eq!(usb, names);
    let net = json(&dir, "devices/net.json")["devices"].clone();
    let usb_nic =
        json!({"name": "enx<mac>", "driver": null, "device": "2-1:1.0", "operstate": "up"});
    let lo = json!({"name": "lo", "driver": null, "device": null, "operstate": "unknown"});
    assert_eq!(net, json!([usb_nic, lo]));
    assert!(!dir.join("out/devices/disks.json").exists());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn scrubs_only_mac_addresses_from_names() {
    assert_eq!(scrub("wlx0123456789ab"), "wlx<mac>");
    for name in ["enp0s31f6", "enx0011", "wlp0s20f3", "enxzz1122334455"] {
        assert_eq!(scrub(name), name);
    }
}

/// An interface that the probe can't read is named without its MAC address in the error, which
/// summary.json records.
#[test]
fn keeps_mac_addresses_out_of_errors() {
    let dir = scratch("devices-error");
    // A directory in place of the interface's state, which reading then fails on.
    let state = dir.join(format!("root{NET}/enx001122334455/operstate"));
    fs::create_dir_all(state).unwrap();
    let error = format!("{:#}", collect(&ctx(&dir)).unwrap_err());
    let path = format!("failed to read {NET}/enx<mac>/operstate: ");
    assert!(error.starts_with(&path), "{error}");
    assert!(!error.contains("001122334455"), "{error}");
    fs::remove_dir_all(dir).unwrap();
}
