// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The probe's records that the check that stopped hv reads (docs/bare-metal.md, "Reports"), which
//! a failure's report shows, so that the bundle alone tells why hv stopped there.

#[cfg(test)]
mod tests;

use std::collections::BTreeMap;

use serde_json::Value;

/// The probe's records that only the stops' facts read, beside the machine record's.
pub const RECORDS: [&str; 2] = ["locks.json", "acpi.json"];

/// The most lines that the report shows of a record.
const MAX_LINES: usize = 200;

/// A record that a check reads: its path under `probe/`, and its keys that the check reads, or
/// none for all of them.
type Reads = &'static [(&'static str, &'static [&'static str])];

/// A record that a check reads, by its path under `probe/`, and what the report shows of it, or
/// `None` where the probe didn't record it.
pub type Fact = (&'static str, Option<String>);

const DMAR: Reads = &[("dmar.json", &[])];
const LOCKS: Reads = &[("hostbridge.json", &[]), ("locks.json", &[])];

/// The records of each check whose facts the probe records, by the check's id: the host bridge's
/// and the lock registers for the locks' checks, the CPUs' identities and what they enumerate for
/// the mitigations', dmar.json for the DMAR's, and acpi.json's parts for the ACPI tables'.
const FACTS: [(&str, Reads); 16] = [
    ("locks-host-bridge", &[("hostbridge.json", &[])]),
    ("locks-closed", LOCKS),
    ("locks-smrr-tseg", LOCKS),
    ("locks-smrr-cpus", &[("locks.json", &[])]),
    ("mitigations", &[("cpu.json", &[])]),
    (
        "acpi-tables",
        &[(
            "acpi.json",
            &[
                "rsdp",
                "regions",
                "regions_error",
                "roots",
                "tables",
                "fadt",
                "madt",
            ],
        )],
    ),
    ("acpi-wsmt", &[("acpi.json", &["wsmt"])]),
    ("survey-cpus", &[("acpi.json", &["madt"])]),
    ("acpi-sleep", &[("acpi.json", &["fadt", "facs"])]),
    ("dmar-present", DMAR),
    ("dmar-table", DMAR),
    ("dmar-units", DMAR),
    ("dmar-unit-count", DMAR),
    ("dmar-unit-window", DMAR),
    (
        "dmar-own-units",
        &[("dmar.json", &[]), ("hostbridge.json", &[])],
    ),
    (
        "acpi-root-view",
        &[("acpi.json", &["rsdp", "roots", "tables", "fadt", "facs"])],
    ),
];

/// The facts that the check `id` reads, from `records`, the probe's by their paths: each record
/// that the check reads, and what the report shows of it. `None` where the report keeps no records
/// of the check's.
pub fn facts(id: &str, records: &BTreeMap<String, Value>) -> Option<Vec<Fact>> {
    let (_, reads) = FACTS.iter().find(|(check, _)| *check == id)?;
    let facts = reads.iter().map(|&(path, keys)| {
        let shown = records.get(path).map(|record| show(record, keys));
        (path, shown)
    });
    Some(facts.collect())
}

/// `record`'s `keys`, or all its keys but its format's, a key to a line, with an array's items a
/// line each, cut at [`MAX_LINES`].
fn show(record: &Value, keys: &[&str]) -> String {
    let compact = |value: &Value| serde_json::to_string(value).unwrap_or_default();
    let mut lines = Vec::new();
    let Some(fields) = record.as_object() else {
        return compact(record) + "\n";
    };
    for (key, value) in fields {
        if key == "format" || !(keys.is_empty() || keys.contains(&key.as_str())) {
            continue;
        }
        match value.as_array().filter(|items| !items.is_empty()) {
            Some(items) => {
                lines.push(format!("\"{key}\": ["));
                lines.extend(items.iter().map(|item| format!("  {}", compact(item))));
                lines.push("]".to_owned());
            }
            None => lines.push(format!("\"{key}\": {}", compact(value))),
        }
    }
    let cut = lines.len() > MAX_LINES;
    lines.truncate(MAX_LINES);
    let mut text: String = lines.iter().map(|line| format!("{line}\n")).collect();
    if cut {
        text +=
            &format!("[report: cut at {MAX_LINES} lines; the bundle's record holds the rest]\n");
    }
    text
}
