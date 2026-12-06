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

/// The first CPU's identity, how many logical CPUs the probe recorded, how many of them a hybrid
/// part has on each core type, and the microcode's revisions. The probe leaves out a CPU whose
/// CPUID it couldn't read, so the count may fall short of the CPUs online. It writes `microcode` as
/// null where Linux doesn't give the revision, and `core_type` as null on a part that isn't hybrid;
/// an entry that doesn't read as the probe writes it leaves the whole record unread.
fn cpu(record: &Value) -> Option<String> {
    let cpus = record["cpus"].as_array()?;
    let identity = |cpu: &Value| {
        let (vendor, signature) = (cpu["vendor"].as_str()?, cpu["signature"].as_str()?);
        let (family, model, stepping) = (
            cpu["family"].as_u64()?,
            cpu["model"].as_u64()?,
            cpu["stepping"].as_u64()?,
        );
        Some(format!(
            "{vendor}, family {family}, model {model:#x}, stepping {stepping} ({signature})"
        ))
    };
    let (mut cores, mut microcode) = (BTreeMap::new(), BTreeSet::new());
    for cpu in cpus {
        identity(cpu)?;
        match cpu.get("core_type")? {
            Value::String(kind) => {
                let name = match kind.as_str() {
                    "0x20" => "E-cores",
                    "0x40" => "P-cores",
                    other => other,
                };
                *cores.entry(name).or_insert(0) += 1;
            }
            Value::Null => {}
            _ => return None,
        }
        match cpu.get("microcode")? {
            Value::String(revision) => {
                microcode.insert(revision.as_str());
            }
            Value::Null => {}
            _ => return None,
        }
    }
    let first = identity(cpus.first()?)?;
    let mut value = format!("{first}; {} logical CPUs recorded", cpus.len());
    if !cores.is_empty() {
        let counts: Vec<_> = cores
            .iter()
            .map(|(name, n)| format!("{n} on {name}"))
            .collect();
        value += &format!("; hybrid: {}", counts.join(", "));
    }
    if !microcode.is_empty() {
        value += &format!("; microcode {}", Vec::from_iter(microcode).join(", "));
    }
    Some(value)
}

/// The firmware's vendor, version, and date, how it booted, Secure Boot, and the TPM. The probe
/// writes `secure_boot` and `tpm` as null where Linux doesn't say, or where there's no TPM; a
/// field that's missing or of another type doesn't read as the probe writes it.
fn firmware(record: &Value) -> Option<String> {
    let bios = record["bios"].as_object()?;
    let bios = |field: &str| match bios.get(field) {
        Some(Value::String(value)) => Some(value.as_str()),
        None => Some("?"),
        Some(_) => None,
    };
    let boot = if record["uefi"].as_bool()? {
        "UEFI"
    } else {
        "legacy BIOS"
    };
    let secure_boot = match record.get("secure_boot")? {
        Value::Bool(true) => "on",
        Value::Bool(false) => "off",
        Value::Null => "not set",
        _ => return None,
    };
    let tpm = match record.get("tpm")? {
        Value::String(version) => format!("TPM {version}"),
        Value::Null => "no TPM".to_owned(),
        _ => return None,
    };
    let (vendor, version, date) = (bios("vendor")?, bios("version")?, bios("date")?);
    Some(format!(
        "{vendor} {version}, {date}; {boot}; Secure Boot {secure_boot}; {tpm}"
    ))
}

/// IA32_FEATURE_CONTROL's values, each with how many CPUs have it, and whether firmware locked it
/// with VMX on outside SMX, as hv needs. A CPU whose MSR the probe couldn't read, which it writes as
/// null or leaves out, counts as unreadable; a value that isn't a hex string doesn't read.
fn feature_control(record: &Value) -> Option<String> {
    let (mut values, mut unreadable) = (BTreeMap::new(), 0);
    for cpu in record["cpus"].as_array()? {
        match cpu.get("msrs")?.as_object()?.get(FEATURE_CONTROL) {
            Some(Value::String(value)) => {
                let bits = u64::from_str_radix(value.strip_prefix("0x")?, 16).ok()?;
                *values.entry(bits).or_insert(0) += 1;
            }
            None | Some(Value::Null) => unreadable += 1,
            Some(_) => return None,
        }
    }
    let mut described: Vec<_> = (values.iter())
        .map(|(bits, n)| {
            let lock = if bits & 1 != 0 { "locked" } else { "unlocked" };
            let vmx = if bits & 4 != 0 { "on" } else { "off" };
            format!("{bits:#x}, {lock}, VMX outside SMX {vmx}, on {n} CPUs")
        })
        .collect();
    if unreadable > 0 {
        described.push(format!("unreadable, on {unreadable} CPUs"));
    }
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
