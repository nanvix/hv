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

/// The kinds of PCI functions whose drivers the record lists, by the start of their class code.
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
    // The probe lists every CPU online, so a record without one doesn't read.
    (!described.is_empty()).then(|| described.join("; "))
}

/// Whether the firmware lists a DMAR, and then its remapping units and RMRRs, or why hv-acpi's
/// parser rejects it, which leaves the probe without its units.
fn iommu(record: &Value) -> Option<String> {
    if !record["present"].as_bool()? {
        return Some("no DMAR".to_owned());
    }
    match record.get("error")? {
        Value::String(error) => return Some(format!("a DMAR that hv-acpi rejects: {error}")),
        Value::Null => {}
        _ => return None,
    }
    let units = record["units"].as_array()?;
    let mut all = 0;
    for unit in units {
        all += usize::from(unit.get("include_pci_all")?.as_bool()?);
    }
    // The probe writes each RMRR as its segment, base, and limit.
    let rmrrs = record["rmrrs"].as_array()?;
    for rmrr in rmrrs {
        for field in ["segment", "base", "limit"] {
            rmrr.get(field)?.as_str()?;
        }
    }
    Some(format!(
        "{} DRHD units, {all} of them INCLUDE_PCI_ALL; {} RMRRs",
        units.len(),
        rmrrs.len()
    ))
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

/// The SMBus controller that holds the TCO timer, the WDAT, the watchdogs that Linux registered,
/// and whether the TCO timer can reset the machine, which an unattended run needs. The probe writes
/// `tco` as null where no controller holds an enabled timer, and `no_reboot_locked` as null where
/// Linux's TCO driver says neither way.
fn watchdog(record: &Value) -> Option<String> {
    let mut parts = Vec::new();
    match record.get("tco")? {
        Value::Object(tco) => parts.push(format!("TCO timer in {}", tco.get("device")?.as_str()?)),
        Value::Null => {}
        _ => return None,
    }
    if record["wdat"].as_bool()? {
        parts.push("WDAT".to_owned());
    }
    let mut names = Vec::new();
    for (name, attributes) in record["devices"].as_object()? {
        match attributes.as_object()?.get("identity") {
            Some(Value::String(identity)) => names.push(format!("{name} ({identity})")),
            None => names.push(name.clone()),
            Some(_) => return None,
        }
    }
    if !names.is_empty() {
        parts.push(format!("Linux's {}", names.join(", ")));
    }
    let reset = match record.get("no_reboot_locked")? {
        Value::Bool(true) => "firmware locked NO_REBOOT, so the TCO timer can't reset the machine",
        Value::Bool(false) => "the TCO timer can reset the machine",
        Value::Null => "whether the TCO timer can reset the machine is unknown",
        _ => return None,
    };
    parts.push(reset.to_owned());
    Some(parts.join("; "))
}

/// The drivers of the machine's display, storage, USB, and network functions, by their PCI classes,
/// with "no driver" for a function without one, which the probe writes as null.
fn devices(record: &Value) -> Option<String> {
    let mut drivers: BTreeMap<usize, BTreeSet<&str>> = BTreeMap::new();
    for function in record["devices"].as_object()?.values() {
        let class = match function.get("attributes")?.as_object()?.get("class") {
            Some(Value::String(class)) => class,
            None => continue,
            Some(_) => return None,
        };
        let driver = match function.get("driver")? {
            Value::String(driver) => driver.as_str(),
            Value::Null => "no driver",
            _ => return None,
        };
        if let Some(kind) = KINDS.iter().position(|(start, _)| class.starts_with(start)) {
            drivers.entry(kind).or_default().insert(driver);
        }
    }
    if drivers.is_empty() {
        return Some("none of these kinds".to_owned());
    }
    let kinds: Vec<_> = (drivers.into_iter())
        .map(|(kind, names)| format!("{}: {}", KINDS[kind].1, Vec::from_iter(names).join(", ")))
        .collect();
    Some(kinds.join("; "))
}

#[cfg(test)]
mod tests;
