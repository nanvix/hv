// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The platform's watchdog, in watchdog.json, which the ladder arms so that a hang ends in a reset
//! (docs/bare-metal.md). It holds the watchdogs that Linux registered, whether the ACPI tables
//! describe one (WDAT), the TCO timer's base and control registers in the configuration space of the
//! Intel SMBus controller that holds the timer, and Linux's log lines about them.
//!
//! The TCO timer resets the machine only if firmware left its NO_REBOOT bit clearable. Linux's
//! iTCO_wdt clears the bit as it probes, and registers a watchdog only if it can. Where firmware
//! locked the bit, it logs that it's "unable to reset NO_REBOOT flag". So the probe reads the bit's
//! state from Linux, and never touches the bit or opens a watchdog, which would start it.

#[cfg(test)]
mod tests;

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::Result;
use serde::Serialize;

use crate::out::hex;
use crate::{Ctx, sys};

/// Where Linux lists its watchdogs.
const WATCHDOGS: &str = "/sys/class/watchdog";

/// The attributes of a watchdog that the probe records. Reading them neither starts nor feeds it.
const ATTRIBUTES: [&str; 6] = [
    "identity",
    "state",
    "timeout",
    "bootstatus",
    "nowayout",
    "status",
];

/// The name that Linux's TCO driver gives its watchdog.
const ITCO: &str = "iTCO_wdt";

/// What iTCO_wdt logs when firmware locked the NO_REBOOT bit.
const NO_REBOOT_LOCKED: &str = "unable to reset NO_REBOOT flag";

/// The PCI devices, by address.
const PCI: &str = "/sys/bus/pci/devices";

/// The SMBus controller's class code (serial bus, SMBus), as sysfs gives it.
const SMBUS: &str = "0x0c0500";

/// TCOBASE's and TCOCTL's offsets in an Intel SMBus controller's configuration space.
const TCOBASE: usize = 0x50;
const TCOCTL: usize = 0x54;

/// watchdog.json.
#[derive(Serialize)]
struct Record {
    /// Each watchdog's attributes, by its name, such as "watchdog0".
    devices: BTreeMap<String, BTreeMap<&'static str, String>>,
    /// Whether the ACPI tables have a WDAT, which describes a watchdog.
    wdat: bool,
    /// The SMBus controller's TCOBASE and TCOCTL, where an Intel one has them.
    tco: Option<Tco>,
    /// Whether firmware locked the TCO timer's NO_REBOOT bit, so that the timer can't reset the
    /// machine: true if iTCO_wdt says so, false if it registered its watchdog, and null otherwise.
    no_reboot_locked: Option<bool>,
    /// Linux's log lines about the TCO timer and the WDAT watchdog.
    log: Vec<String>,
}

#[derive(Serialize)]
struct Tco {
    /// The SMBus controller's PCI address.
    device: String,
    tcobase: String,
    tcoctl: String,
}

/// Writes watchdog.json. It removes an earlier run's record first, so that it can't pass for this
/// run's if this run fails before writing it.
pub fn collect(ctx: &Ctx) -> Result<()> {
    ctx.out.remove("watchdog.json")?;
    let root = &ctx.root;
    let mut devices = BTreeMap::new();
    for name in sys::list(root, WATCHDOGS)?.unwrap_or_default() {
        let mut attributes = BTreeMap::new();
        for attribute in ATTRIBUTES {
            if let Some(value) = sys::text(root, &format!("{WATCHDOGS}/{name}/{attribute}"))? {
                attributes.insert(attribute, value);
            }
        }
        devices.insert(name, attributes);
    }
    let log: Vec<String> = (sys::kmsg(root)?.unwrap_or_default().into_iter())
        .filter(|line| line.contains(ITCO) || line.contains("wdat_wdt"))
        .collect();
    let itco = devices
        .values()
        .any(|device| device.get("identity").map(String::as_str) == Some(ITCO));
    let no_reboot_locked = if log.iter().any(|line| line.contains(NO_REBOOT_LOCKED)) {
        Some(true)
    } else {
        itco.then_some(false)
    };
    let record = Record {
        devices,
        wdat: sys::exists(root, "/sys/firmware/acpi/tables/WDAT")?,
        tco: tco(root)?,
        no_reboot_locked,
        log,
    };
    ctx.out.json("watchdog.json", &record)
}

/// The TCO registers of the first Intel SMBus controller that holds the TCO timer, from its
/// configuration space as Linux reads it. Only some chipsets keep TCOBASE and TCOCTL there;
/// elsewhere, as on ICH9, those offsets hold other registers. Linux's i2c-i801 knows which from its
/// device table, and registers an iTCO_wdt device under the controller only where the controller
/// holds an enabled TCO timer, so the probe reads the registers only then.
fn tco(root: &Path) -> Result<Option<Tco>> {
    for device in sys::list(root, PCI)?.unwrap_or_default() {
        let dir = format!("{PCI}/{device}");
        let field = |field: &str| sys::text(root, &format!("{dir}/{field}"));
        if field("vendor")?.as_deref() != Some("0x8086")
            || field("class")?.as_deref() != Some(SMBUS)
        {
            continue;
        }
        let children = sys::list(root, &dir)?.unwrap_or_default();
        if !children.iter().any(|child| child.starts_with(ITCO)) {
            continue;
        }
        let Some(config) = sys::read(root, &format!("{dir}/config"))? else {
            continue;
        };
        let doubleword =
            |at: usize| Some(u32::from_le_bytes(config.get(at..at + 4)?.try_into().ok()?));
        if let (Some(tcobase), Some(tcoctl)) = (doubleword(TCOBASE), doubleword(TCOCTL)) {
            return Ok(Some(Tco {
                device,
                tcobase: hex(tcobase),
                tcoctl: hex(tcoctl),
            }));
        }
    }
    Ok(None)
}
