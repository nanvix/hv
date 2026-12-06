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
            "hostbridge.json",
            json!({ "vendor": "0xabcd", "device": "0x1234", "known": false }),
        ),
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
        (
            "Host bridge",
            "0xabcd:0x1234, not in hv's lock table, so hv refuses it",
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
    let items: BTreeMap<_, _> = items(&records).into_iter().collect();
    assert_eq!(items["CPU"], "not recorded");
    // A record that doesn't read as the probe writes it says nothing.
    assert_eq!(items["Firmware"], "not recorded");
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
}
