// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::collections::BTreeMap;

use serde_json::{Value, json};

use super::{MAX_LINES, facts};

/// The probe's records of a made-up machine, as the probe writes them.
fn records() -> BTreeMap<String, Value> {
    [
        (
            "hostbridge.json",
            json!({ "format": 1, "vendor": "abcd", "device": "1234", "known": false,
                    "config": { "0x0": "0x1234abcd" } }),
        ),
        (
            "acpi.json",
            json!({ "format": 1, "fadt": { "hw_reduced": false }, "facs": null,
                    "madt": { "processors": [{ "uid": 0 }, { "uid": 1 }] }, "tables": [],
                    "wsmt": [{ "flags": "0x4" }] }),
        ),
    ]
    .map(|(path, record)| (path.to_owned(), record))
    .into()
}

#[test]
fn shows_what_the_stopping_check_reads() {
    let records = records();
    let bridge = facts("locks-host-bridge", &records).unwrap();
    let shown = "\"config\": {\"0x0\":\"0x1234abcd\"}\n\"device\": \"1234\"\n\"known\": false\n\
                 \"vendor\": \"abcd\"\n";
    assert_eq!(bridge, [("hostbridge.json", Some(shown.to_owned()))]);
    // A check reads some of acpi.json's keys, an array's items a line each.
    let madt = facts("survey-cpus", &records).unwrap();
    let shown = "\"madt\": {\"processors\":[{\"uid\":0},{\"uid\":1}]}\n";
    assert_eq!(madt, [("acpi.json", Some(shown.to_owned()))]);
    let sleep = facts("acpi-sleep", &records).unwrap();
    let shown = "\"facs\": null\n\"fadt\": {\"hw_reduced\":false}\n";
    assert_eq!(sleep, [("acpi.json", Some(shown.to_owned()))]);
    let wsmt = facts("acpi-wsmt", &records).unwrap();
    let shown = "\"wsmt\": [\n  {\"flags\":\"0x4\"}\n]\n";
    assert_eq!(wsmt, [("acpi.json", Some(shown.to_owned()))]);
    // hv's table lookup parses the FADT and the MADT too.
    let tables = facts("acpi-tables", &records).unwrap();
    let shown = "\"fadt\": {\"hw_reduced\":false}\n\"madt\": {\"processors\":[{\"uid\":0},{\"uid\":1}]}\n\
                 \"tables\": []\n";
    assert_eq!(tables, [("acpi.json", Some(shown.to_owned()))]);
    // A record that the probe didn't write shows as such; a check whose facts aren't the probe's
    // records has none.
    let closed = facts("locks-closed", &records).unwrap();
    assert_eq!(closed[1], ("locks.json", None));
    assert_eq!(
        facts("dmar-units", &records).unwrap(),
        [("dmar.json", None)]
    );
    assert_eq!(facts("x2apic", &records), None);
}

#[test]
fn cuts_a_long_record() {
    let processors: Vec<_> = (0..300).map(|uid| json!({ "uid": uid })).collect();
    let records = [("acpi.json".to_owned(), json!({ "tables": processors }))].into();
    let shown = facts("acpi-root-view", &records).unwrap()[0]
        .1
        .clone()
        .unwrap();
    let lines: Vec<_> = shown.lines().collect();
    assert_eq!(lines.len(), MAX_LINES + 1);
    assert_eq!(lines[0], "\"tables\": [");
    assert_eq!(lines[1], "  {\"uid\":0}");
    assert!(lines[MAX_LINES].starts_with("[report: cut at 200 lines"));
}
