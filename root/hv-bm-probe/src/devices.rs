// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The machine's devices, in `devices/`, from what Linux lists in sysfs, without what would
//! identify the machine itself:
//! - `pci.json`: each PCI function's IDs, class, revision, driver, IOMMU group, and resources, its
//!   BARs among them;
//! - `usb.json`: each USB device's IDs, class, speed, and names, but not its serial number;
//! - `net.json`: each network interface's driver, device, and state, but not its MAC address, which
//!   systemd puts in the names of some adapters, as in `enx001122334455`, nor in what the probe
//!   says when it can't read an interface.
//!
//! The probe reads no device's configuration space, so no serial-number capability either.

#[cfg(test)]
mod tests;

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Result, anyhow};
use serde::Serialize;

use crate::{Ctx, sys};

const PCI: &str = "/sys/bus/pci/devices";
const USB: &str = "/sys/bus/usb/devices";
const NET: &str = "/sys/class/net";

/// The attributes of a PCI function that pci.json records.
const PCI_ATTRIBUTES: [&str; 6] = [
    "vendor",
    "device",
    "subsystem_vendor",
    "subsystem_device",
    "class",
    "revision",
];

/// The attributes of a USB device that usb.json records: not its `serial`.
const USB_ATTRIBUTES: [&str; 6] = [
    "idVendor",
    "idProduct",
    "bDeviceClass",
    "speed",
    "manufacturer",
    "product",
];

/// A PCI function.
#[derive(Serialize)]
struct Pci {
    attributes: BTreeMap<&'static str, String>,
    /// Its driver's and its IOMMU group's names, where it has them.
    driver: Option<String>,
    iommu_group: Option<String>,
    /// The resources that Linux assigned it, by their place in `resource`: BARs 0 to 5, then the
    /// expansion ROM, and a bridge's windows.
    resources: Vec<Resource>,
}

/// A line of a PCI function's `resource`: its first and last address, and its flags.
#[derive(Serialize)]
struct Resource {
    index: usize,
    start: String,
    end: String,
    flags: String,
}

/// A network interface.
#[derive(Serialize)]
struct Net {
    /// Its name, with a MAC address in it replaced by `<mac>`.
    name: String,
    driver: Option<String>,
    /// Its device's sysfs name, such as a PCI address; none for a virtual interface.
    device: Option<String>,
    operstate: Option<String>,
}

#[derive(Serialize)]
struct Devices<T> {
    devices: T,
}

/// Writes devices/pci.json, devices/usb.json, and devices/net.json, in a directory that holds only
/// this run's records.
pub fn collect(ctx: &Ctx) -> Result<()> {
    let root = &ctx.root;
    ctx.out.clear("devices")?;
    let mut pci = BTreeMap::new();
    for name in sys::list(root, PCI)?.unwrap_or_default() {
        let dir = format!("{PCI}/{name}");
        let resource = sys::text(root, &format!("{dir}/resource"))?;
        let function = Pci {
            attributes: attributes(root, &dir, &PCI_ATTRIBUTES)?,
            driver: sys::link(root, &format!("{dir}/driver"))?,
            iommu_group: sys::link(root, &format!("{dir}/iommu_group"))?,
            resources: resources(&resource.unwrap_or_default()),
        };
        pci.insert(name, function);
    }
    let pci = Devices { devices: pci };
    ctx.out.json("devices/pci.json", &pci)?;
    let mut usb = BTreeMap::new();
    for name in sys::list(root, USB)?.unwrap_or_default() {
        // Interfaces, such as 1-1:1.0, aren't devices.
        if !name.contains(':') {
            let dir = format!("{USB}/{name}");
            usb.insert(name, attributes(root, &dir, &USB_ATTRIBUTES)?);
        }
    }
    let usb = Devices { devices: usb };
    ctx.out.json("devices/usb.json", &usb)?;
    let mut net = Vec::new();
    for name in sys::list(root, NET)?.unwrap_or_default() {
        net.push(interface(root, &name)?);
    }
    ctx.out.json("devices/net.json", &Devices { devices: net })
}

/// The network interface `name`. An error names it as net.json does, without a MAC address, since
/// summary.json and the probe's output carry the error.
fn interface(root: &Path, name: &str) -> Result<Net> {
    let read = |attribute: &str, link: bool| {
        let path = format!("{NET}/{name}/{attribute}");
        let value = if link {
            sys::link(root, &path)
        } else {
            sys::text(root, &path)
        };
        value.map_err(|error| {
            let path = format!("{NET}/{}/{attribute}", scrub(name));
            anyhow!("failed to read {path}: {}", error.root_cause())
        })
    };
    Ok(Net {
        name: scrub(name),
        driver: read("device/driver", true)?,
        device: read("device", true)?,
        operstate: read("operstate", false)?,
    })
}

/// The `attributes` of the device whose sysfs directory is `dir`, those that it has.
fn attributes(
    root: &Path,
    dir: &str,
    attributes: &[&'static str],
) -> Result<BTreeMap<&'static str, String>> {
    let mut values = BTreeMap::new();
    for &attribute in attributes {
        if let Some(value) = sys::text(root, &format!("{dir}/{attribute}"))? {
            values.insert(attribute, value);
        }
    }
    Ok(values)
}

/// The resources in a PCI function's `resource` that Linux assigned: those not all zeros.
fn resources(text: &str) -> Vec<Resource> {
    let mut resources = Vec::new();
    for (index, line) in text.lines().enumerate() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        let &[start, end, flags] = &fields[..] else {
            continue;
        };
        let zero = |field: &str| field.trim_start_matches("0x").bytes().all(|b| b == b'0');
        if !(zero(start) && zero(end) && zero(flags)) {
            resources.push(Resource {
                index,
                start: start.to_owned(),
                end: end.to_owned(),
                flags: flags.to_owned(),
            });
        }
    }
    resources
}

/// The interface name `name`, with the MAC address that systemd names a USB or wireless adapter
/// after replaced by `<mac>`.
fn scrub(name: &str) -> String {
    for prefix in ["enx", "wlx", "wwx"] {
        if let Some(mac) = name.strip_prefix(prefix)
            && mac.len() == 12
            && mac.chars().all(|c| c.is_ascii_hexdigit())
        {
            return format!("{prefix}<mac>");
        }
    }
    name.to_owned()
}
