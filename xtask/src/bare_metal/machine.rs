// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The machine's record (docs/bare-metal.md, "Machine record"), from the records of the last probe
//! that ran: what bring-up needs to know of the machine, an item to a line.

use std::collections::{BTreeMap, BTreeSet};

use serde_json::Value;

/// The probe's records that the machine's record reads, by their paths under `probe/`.
pub const RECORDS: [&str; 4] = ["cpu.json", "firmware.json", "vmx.json", "hostbridge.json"];

/// IA32_FEATURE_CONTROL's index, as vmx.json names it.
const FEATURE_CONTROL: &str = "0x3a";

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
        ("Host bridge", item("hostbridge.json", host_bridge)),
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

#[cfg(test)]
mod tests;
