// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::collections::BTreeMap;

use serde_json::{Value, json};

use super::items;

/// The probe's records of a made-up machine, as the probe writes them.
fn records() -> BTreeMap<String, Value> {
    let cpu = |cpu, core| {
        json!({ "cpu": cpu, "vendor": "GenuineIntel", "signature": "0x12345", "family": 6,
                "model": 18, "stepping": 3, "microcode": "0x42", "core_type": core })
    };
    let pci = json!({ "devices": {
        "0000:00:02.0": { "attributes": { "class": "0x030000" }, "driver": "i915" },
        "0000:00:14.0": { "attributes": { "class": "0x0c0330" }, "driver": null },
        "0000:01:00.0": { "attributes": { "class": "0x010802" }, "driver": "nvme" },
        "0000:02:00.0": { "attributes": { "class": "0x020000" }, "driver": "e1000e" },
        "0000:00:1f.4": { "attributes": { "class": "0x0c0500" }, "driver": "i801_smbus" } } });
    [
        (
            "cpu.json",
            json!({ "cpus": [cpu(0, "0x40"), cpu(1, "0x20"), cpu(2, "0x20")] }),
        ),
        (
            "firmware.json",
            json!({ "bios": { "vendor": "Acme", "version": "1.2", "date": "01/02/2026" },
                    "uefi": true, "secure_boot": false, "tpm": "2" }),
        ),
        (
            "vmx.json",
            json!({ "cpus": [{ "cpu": 0, "msrs": { "0x3a": "0x5" } },
                             { "cpu": 1, "msrs": { "0x3a": "0x1" } },
                             { "cpu": 2, "msrs": { "0x3a": null } }] }),
        ),
        (
            "dmar.json",
            json!({ "present": true, "error": null, "rmrrs": [{}],
                    "units": [{ "include_pci_all": false }, { "include_pci_all": true }] }),
        ),
        (
            "hostbridge.json",
            json!({ "vendor": "0xabcd", "device": "0x1234", "known": false }),
        ),
        (
            "watchdog.json",
            json!({ "devices": { "watchdog0": {} }, "wdat": false,
                    "tco": { "device": "0000:00:1f.4" }, "no_reboot_locked": false }),
        ),
        ("devices/pci.json", pci),
    ]
    .map(|(path, record)| (path.to_owned(), record))
    .into()
}

#[test]
fn reads_each_item_from_the_probes_records() {
    let items: BTreeMap<_, _> = items(&records()).into_iter().collect();
    let expected = [
        (
            "CPU",
            "GenuineIntel, family 6, model 0x12, stepping 3 (0x12345); 3 logical CPUs; hybrid: 2 \
             E-cores, 1 P-cores; microcode 0x42",
        ),
        (
            "Firmware",
            "Acme 1.2, 01/02/2026; UEFI; Secure Boot off; TPM 2",
        ),
        (
            "IA32_FEATURE_CONTROL",
            "0x1, locked, VMX outside SMX off, on 1 CPUs; 0x5, locked, VMX outside SMX on, on 1 \
             CPUs; unreadable, on 1 CPUs",
        ),
        ("IOMMU", "2 DRHD units, 1 of them INCLUDE_PCI_ALL; 1 RMRRs"),
        (
            "Host bridge",
            "0xabcd:0x1234, not in hv's lock table, so hv refuses it",
        ),
        (
            "Watchdog",
            "TCO timer in 0000:00:1f.4; Linux's watchdog0; the TCO timer can reset the machine",
        ),
        (
            "Devices",
            "display: i915; storage: nvme; USB: no driver; network: e1000e",
        ),
    ];
    for (item, value) in expected {
        assert_eq!(items[item], value, "{item}");
    }
}

#[test]
fn says_what_the_probe_didnt_record() {
    let mut records = records();
    records.remove("cpu.json");
    records.insert(
        "dmar.json".into(),
        json!({ "present": false, "units": [], "rmrrs": [] }),
    );
    records.insert("firmware.json".into(), json!({ "uefi": "yes" }));
    let items: BTreeMap<_, _> = items(&records).into_iter().collect();
    assert_eq!(items["CPU"], "not recorded");
    assert_eq!(items["IOMMU"], "no DMAR");
    // A record that doesn't read as the probe writes it says nothing.
    assert_eq!(items["Firmware"], "not recorded");
}
