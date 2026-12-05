// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The machine's record (docs/bare-metal.md, "Machine record"), from the records of the last probe
//! that ran: what bring-up needs to know of the machine, an item to a line.

use std::collections::{BTreeMap, BTreeSet};

use serde_json::Value;

/// The probe's records that the machine's record reads, by their paths under `probe/`.
pub const RECORDS: [&str; 7] = [
    "cpu.json",
    "firmware.json",
    "vmx.json",
    "dmar.json",
    "hostbridge.json",
    "watchdog.json",
    "devices/pci.json",
];

/// IA32_FEATURE_CONTROL's index, as vmx.json names it.
const FEATURE_CONTROL: &str = "0x3a";

/// The PCI classes of the devices that the record lists, by the start of the class code, and
/// their kinds.
const KINDS: [(&str, &str); 4] = [
    ("0x03", "display"),
    ("0x01", "storage"),
    ("0x0c03", "USB"),
    ("0x02", "network"),
];

/// The record's items and their values, from the probe's `records` by their paths under `probe/`.
/// An item whose record is missing, or doesn't read as the probe writes it, is "not recorded".
pub fn items(records: &BTreeMap<String, Value>) -> Vec<(&'static str, String)> {
    let item = |path: &str, read: fn(&Value) -> Option<String>| {
        let value = records.get(path).and_then(read);
        value.unwrap_or_else(|| "not recorded".to_owned())
    };
    vec![
        ("CPU", item("cpu.json", cpu)),
        ("Firmware", item("firmware.json", firmware)),
        ("IA32_FEATURE_CONTROL", item("vmx.json", feature_control)),
        ("IOMMU", item("dmar.json", iommu)),
        ("Host bridge", item("hostbridge.json", host_bridge)),
        ("Watchdog", item("watchdog.json", watchdog)),
        ("Devices", item("devices/pci.json", devices)),
    ]
}

/// The first CPU's identity, how many CPUs there are, how many of each core type a hybrid part
/// has, and the microcode's revisions.
fn cpu(record: &Value) -> Option<String> {
    let cpus = record["cpus"].as_array()?;
    let first = cpus.first()?;
    let (vendor, signature) = (first["vendor"].as_str()?, first["signature"].as_str()?);
    let (family, model, stepping) = (
        &first["family"],
        first["model"].as_u64()?,
        &first["stepping"],
    );
    let mut value = format!(
        "{vendor}, family {family}, model {model:#x}, stepping {stepping} ({signature}); {} \
         logical CPUs",
        cpus.len()
    );
    let mut cores = BTreeMap::new();
    for kind in cpus.iter().filter_map(|cpu| cpu["core_type"].as_str()) {
        let name = match kind {
            "0x20" => "E-cores",
            "0x40" => "P-cores",
            other => other,
        };
        *cores.entry(name).or_insert(0) += 1;
    }
    if !cores.is_empty() {
        let counts: Vec<_> = cores
            .iter()
            .map(|(name, n)| format!("{n} {name}"))
            .collect();
        value += &format!("; hybrid: {}", counts.join(", "));
    }
    let microcode: BTreeSet<_> = cpus
        .iter()
        .filter_map(|cpu| cpu["microcode"].as_str())
        .collect();
    if !microcode.is_empty() {
        value += &format!("; microcode {}", Vec::from_iter(microcode).join(", "));
    }
    Some(value)
}

/// The firmware's vendor, version, and date, how it booted, Secure Boot, and the TPM.
fn firmware(record: &Value) -> Option<String> {
    let bios = |field: &str| record["bios"][field].as_str().unwrap_or("?").to_owned();
    let boot = if record["uefi"].as_bool()? {
        "UEFI"
    } else {
        "legacy BIOS"
    };
    let secure_boot = match record["secure_boot"].as_bool() {
        Some(true) => "on",
        Some(false) => "off",
        None => "not set",
    };
    let tpm = record["tpm"]
        .as_str()
        .map_or("no TPM".to_owned(), |v| format!("TPM {v}"));
    let (vendor, version, date) = (bios("vendor"), bios("version"), bios("date"));
    Some(format!(
        "{vendor} {version}, {date}; {boot}; Secure Boot {secure_boot}; {tpm}"
    ))
}

/// IA32_FEATURE_CONTROL's values, each with how many CPUs have it, and whether firmware locked it
/// with VMX on outside SMX, as hv needs.
fn feature_control(record: &Value) -> Option<String> {
    let mut values = BTreeMap::new();
    for cpu in record["cpus"].as_array()? {
        let value = cpu["msrs"][FEATURE_CONTROL]
            .as_str()
            .unwrap_or("unreadable");
        *values.entry(value).or_insert(0) += 1;
    }
    let described: Vec<_> = (values.iter())
        .map(|(&value, n)| {
            let bits = u64::from_str_radix(value.trim_start_matches("0x"), 16).ok();
            let meaning = bits.map_or("".to_owned(), |bits| {
                let lock = if bits & 1 != 0 { "locked" } else { "unlocked" };
                let vmx = if bits & 4 != 0 { "on" } else { "off" };
                format!(", {lock}, VMX outside SMX {vmx}")
            });
            format!("{value}{meaning}, on {n} CPUs")
        })
        .collect();
    Some(described.join("; "))
}

/// Whether the firmware lists a DMAR, its remapping units, and its RMRRs.
fn iommu(record: &Value) -> Option<String> {
    if !record["present"].as_bool()? {
        return Some("no DMAR".to_owned());
    }
    let units = record["units"].as_array()?;
    let all = (units.iter())
        .filter(|unit| unit["include_pci_all"].as_bool() == Some(true))
        .count();
    let rmrrs = record["rmrrs"].as_array().map_or(0, Vec::len);
    let mut value = format!(
        "{} DRHD units, {all} of them INCLUDE_PCI_ALL; {rmrrs} RMRRs",
        units.len()
    );
    if let Some(error) = record["error"].as_str() {
        value += &format!("; hv-acpi rejects the DMAR: {error}");
    }
    Some(value)
}

/// The host bridge's IDs, and whether hv's lock table knows it, which hv requires.
fn host_bridge(record: &Value) -> Option<String> {
    let (vendor, device) = (record["vendor"].as_str()?, record["device"].as_str()?);
    let known = if record["known"].as_bool()? {
        "in hv's lock table"
    } else {
        "not in hv's lock table, so hv refuses it"
    };
    Some(format!("{vendor}:{device}, {known}"))
}

/// The watchdogs that the machine has, and whether the TCO timer can reset it, which an unattended
/// run needs.
fn watchdog(record: &Value) -> Option<String> {
    let mut parts = Vec::new();
    if let Some(device) = record["tco"]["device"].as_str() {
        parts.push(format!("TCO timer in {device}"));
    }
    if record["wdat"].as_bool()? {
        parts.push("WDAT".to_owned());
    }
    if let Some(devices) = record["devices"].as_object().filter(|d| !d.is_empty()) {
        let names: Vec<_> = devices.keys().map(String::as_str).collect();
        parts.push(format!("Linux's {}", names.join(", ")));
    }
    parts.push(
        match record["no_reboot_locked"].as_bool() {
            Some(true) => "firmware locked NO_REBOOT, so the TCO timer can't reset the machine",
            Some(false) => "the TCO timer can reset the machine",
            None => "whether the TCO timer can reset the machine is unknown",
        }
        .to_owned(),
    );
    Some(parts.join("; "))
}

/// The drivers of the machine's display, storage, USB, and network functions, from their PCI
/// classes.
fn devices(record: &Value) -> Option<String> {
    let mut drivers: BTreeMap<usize, BTreeSet<&str>> = BTreeMap::new();
    for function in record["devices"].as_object()?.values() {
        let class = function["attributes"]["class"].as_str().unwrap_or_default();
        if let Some(kind) = KINDS.iter().position(|(start, _)| class.starts_with(start)) {
            let driver = function["driver"].as_str().unwrap_or("no driver");
            drivers.entry(kind).or_default().insert(driver);
        }
    }
    let kinds: Vec<_> = (drivers.iter())
        .map(|(&kind, names)| {
            format!(
                "{}: {}",
                KINDS[kind].1,
                Vec::from_iter(names.clone()).join(", ")
            )
        })
        .collect();
    Some(if kinds.is_empty() {
        "none of these kinds".to_owned()
    } else {
        kinds.join("; ")
    })
}

#[cfg(test)]
mod tests;
