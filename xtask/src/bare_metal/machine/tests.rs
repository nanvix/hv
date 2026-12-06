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
        "0000:00:1f.4": { "attributes": { "class": "0x0c0500" }, "driver": "i801_smbus" },
        "0000:00:1f.5": { "attributes": {}, "driver": null } } });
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
            json!({ "present": true, "error": null,
                    "rmrrs": [{ "segment": "0x0", "base": "0x7c000000", "limit": "0x7fffffff" }],
                    "units": [{ "include_pci_all": false }, { "include_pci_all": true }] }),
        ),
        (
            "hostbridge.json",
            json!({ "vendor": "0xabcd", "device": "0x1234", "known": false }),
        ),
        (
            "watchdog.json",
            json!({ "devices": { "watchdog0": { "identity": "iTCO_wdt" } }, "wdat": false,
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
            "GenuineIntel, family 6, model 0x12, stepping 3 (0x12345); 3 logical CPUs recorded; \
             hybrid: 2 on E-cores, 1 on P-cores; microcode 0x42",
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
            "TCO timer in 0000:00:1f.4; Linux's watchdog0 (iTCO_wdt); the TCO timer can reset the \
             machine",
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
    records.insert("firmware.json".into(), json!({ "uefi": "yes" }));
    records.insert(
        "dmar.json".into(),
        json!({ "present": false, "error": null, "units": [], "rmrrs": [] }),
    );
    let items: BTreeMap<_, _> = items(&records).into_iter().collect();
    assert_eq!(items["CPU"], "not recorded");
    // A record that doesn't read as the probe writes it says nothing.
    assert_eq!(items["Firmware"], "not recorded");
    assert_eq!(items["IOMMU"], "no DMAR");
}

#[test]
fn reads_each_record_only_as_the_probe_writes_it() {
    let read = |path: &str, record: Value| {
        let mut records = records();
        records.insert(path.into(), record);
        let items: BTreeMap<_, _> = items(&records).into_iter().collect();
        items
    };
    let firmware = |secure_boot: Value, tpm: Value| {
        let record = json!({ "bios": {}, "uefi": true, "secure_boot": secure_boot, "tpm": tpm });
        read("firmware.json", record)["Firmware"].clone()
    };
    // The probe's nulls say something: Linux doesn't say, or there's no TPM.
    assert_eq!(
        firmware(Value::Null, Value::Null),
        "? ?, ?; UEFI; Secure Boot not set; no TPM"
    );
    assert_eq!(firmware(json!("yes"), Value::Null), "not recorded");
    assert_eq!(firmware(json!(true), json!(2)), "not recorded");
    let cpu = json!({ "cpus": [{ "vendor": "GenuineIntel", "signature": "0x12345",
                                 "family": "6", "model": 18, "stepping": 3 }] });
    assert_eq!(read("cpu.json", cpu)["CPU"], "not recorded");
    let two_cpus = |second: Value| {
        let first = json!({ "vendor": "GenuineIntel", "signature": "0x12345", "family": 6,
                            "model": 18, "stepping": 3, "microcode": null, "core_type": null });
        read("cpu.json", json!({ "cpus": [first, second] }))["CPU"].clone()
    };
    // The probe's nulls say something: Linux doesn't give the revision, or the part isn't hybrid.
    let second = json!({ "vendor": "GenuineIntel", "signature": "0x12345", "family": 6,
                         "model": 18, "stepping": 3, "microcode": "0x42", "core_type": null });
    assert_eq!(
        two_cpus(second.clone()),
        "GenuineIntel, family 6, model 0x12, stepping 3 (0x12345); 2 logical CPUs recorded; \
         microcode 0x42"
    );
    // An entry past the first that doesn't read as the probe writes it leaves the record unread.
    for field in ["microcode", "core_type", "stepping"] {
        let mut wrong = second.clone();
        wrong[field] = json!(1.5);
        assert_eq!(two_cpus(wrong), "not recorded", "{field}");
    }
    assert_eq!(two_cpus(json!(false)), "not recorded");
    assert_eq!(two_cpus(json!({})), "not recorded");
    let vmx = |msrs: Value| read("vmx.json", json!({ "cpus": [{ "cpu": 0, "msrs": msrs }] }));
    assert_eq!(
        vmx(json!({}))["IA32_FEATURE_CONTROL"],
        "unreadable, on 1 CPUs"
    );
    assert_eq!(
        vmx(json!({ "0x3a": "zz" }))["IA32_FEATURE_CONTROL"],
        "not recorded"
    );
    let cpus = read("vmx.json", json!({ "cpus": [false] }));
    assert_eq!(cpus["IA32_FEATURE_CONTROL"], "not recorded");
    let cpus = read("vmx.json", json!({ "cpus": [] }));
    assert_eq!(cpus["IA32_FEATURE_CONTROL"], "not recorded");
    let dmar = |error: Value, all: Value| {
        let record = json!({ "present": true, "error": error, "rmrrs": [],
                             "units": [{ "include_pci_all": all }] });
        read("dmar.json", record)["IOMMU"].clone()
    };
    // hv-acpi's parser rejected the DMAR, so the probe has no units to show.
    assert_eq!(
        dmar(json!("BadLength"), json!(false)),
        "a DMAR that hv-acpi rejects: BadLength"
    );
    assert_eq!(dmar(Value::Null, json!("yes")), "not recorded");
    assert_eq!(dmar(json!(1), json!(true)), "not recorded");
    for rmrr in [
        Value::Null,
        json!(false),
        json!({ "segment": "0x0", "base": "0x7c000000" }),
    ] {
        let record = json!({ "present": true, "error": null, "rmrrs": [rmrr], "units": [] });
        assert_eq!(read("dmar.json", record)["IOMMU"], "not recorded", "{rmrr}");
    }
    let watchdog = |tco: Value, devices: Value, locked: Value| {
        let record = json!({ "devices": devices, "wdat": true, "tco": tco,
                             "no_reboot_locked": locked });
        read("watchdog.json", record)["Watchdog"].clone()
    };
    // The probe's nulls say something: no controller holds an enabled timer, or Linux's TCO
    // driver says neither way.
    assert_eq!(
        watchdog(Value::Null, json!({ "watchdog0": {} }), Value::Null),
        "WDAT; Linux's watchdog0; whether the TCO timer can reset the machine is unknown"
    );
    assert_eq!(
        watchdog(Value::Null, json!({}), json!(true)),
        "WDAT; firmware locked NO_REBOOT, so the TCO timer can't reset the machine"
    );
    assert_eq!(
        watchdog(json!("0000:00:1f.4"), json!({}), Value::Null),
        "not recorded"
    );
    assert_eq!(
        watchdog(
            Value::Null,
            json!({ "watchdog0": { "identity": 1 } }),
            Value::Null
        ),
        "not recorded"
    );
    assert_eq!(
        watchdog(Value::Null, json!({}), json!("no")),
        "not recorded"
    );
    let devices = |function: Value| {
        let record = json!({ "devices": { "0000:00:02.0": function } });
        read("devices/pci.json", record)["Devices"].clone()
    };
    assert_eq!(
        devices(json!({ "attributes": { "class": "0x0c0500" }, "driver": null })),
        "none of these kinds"
    );
    assert_eq!(
        devices(json!({ "attributes": { "class": 3 }, "driver": "i915" })),
        "not recorded"
    );
    assert_eq!(
        devices(json!({ "attributes": { "class": "0x030000" }, "driver": false })),
        "not recorded"
    );
    assert_eq!(
        devices(json!({ "attributes": { "class": "0x030000" } })),
        "not recorded"
    );
}
