// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VT-d's remapping units and reserved memory, in dmar.json: the DMAR's units, each with its PCI
//! segment, register base and size, and flags, and the version and capability registers that
//! Linux's IOMMU driver read from it, and the DMAR's RMRRs. The driver lists the units that it
//! drives in sysfs (`intel_iommu=on`, which the ladder's native boot sets); the table's bytes are
//! acpi.rs's acpi/DMAR.bin.

#[cfg(test)]
mod tests;

use std::path::Path;

use anyhow::{Context, Result};
use hv_acpi::dmar::{Dmar, INCLUDE_PCI_ALL, RemappingStructure};
use serde::Serialize;

use crate::out::hex;
use crate::{Ctx, acpi, sys};

/// Where Linux lists the IOMMUs.
const IOMMUS: &str = "/sys/class/iommu";

/// dmar.json.
#[derive(Serialize)]
struct Record {
    /// Whether the firmware lists a DMAR.
    present: bool,
    /// Why hv-acpi's parser rejects the DMAR, if it does.
    error: Option<String>,
    /// The Host Address Width field (the DMA address width, in bits, minus one), and the flags.
    haw: Option<String>,
    flags: Option<String>,
    units: Vec<Unit>,
    rmrrs: Vec<Rmrr>,
    /// The units that Linux's driver lists, whether or not the DMAR has them.
    linux: Vec<Registers>,
}

/// A DRHD, and the registers that Linux read from its unit, if Linux lists it.
#[derive(Serialize)]
struct Unit {
    segment: String,
    base: String,
    /// The size field, whose bits 3:0 say that the registers take 2^n pages.
    size: String,
    flags: String,
    include_pci_all: bool,
    linux: Option<Registers>,
}

/// An RMRR: the memory, `base..=limit`, that the devices of its scope keep using for DMA.
#[derive(Serialize)]
struct Rmrr {
    segment: String,
    base: String,
    limit: String,
}

/// A unit as Linux's driver lists it.
#[derive(Clone, Serialize)]
struct Registers {
    /// Linux's name for the unit, such as "dmar0".
    name: String,
    base: String,
    /// VER_REG's major and minor version, as "major:minor".
    version: String,
    cap: String,
    ecap: String,
}

/// Writes dmar.json. If Linux lists a unit without its registers, the collector writes the record
/// without Linux's units, and then fails. It removes an earlier run's record first, so that it can't
/// pass for this run's if this run fails before writing it.
pub fn collect(ctx: &Ctx) -> Result<()> {
    ctx.out.remove("dmar.json")?;
    let (linux, failed) = match sysfs(&ctx.root) {
        Ok(units) => (units, None),
        Err(error) => (Vec::new(), Some(error)),
    };
    let mut record = Record {
        present: false,
        error: None,
        haw: None,
        flags: None,
        units: Vec::new(),
        rmrrs: Vec::new(),
        linux,
    };
    if let Some(bytes) = acpi::table(ctx, b"DMAR")? {
        record.present = true;
        match Dmar::parse(&bytes) {
            Ok(dmar) => read(&dmar, &mut record),
            Err(error) => record.error = Some(format!("{error:?}")),
        }
    }
    ctx.out.json("dmar.json", &record)?;
    failed.map_or(Ok(()), Err)
}

/// Copies the DMAR's fields, units and RMRRs into `record`, each unit with Linux's registers.
fn read(dmar: &Dmar, record: &mut Record) {
    record.haw = Some(hex(dmar.host_address_width()));
    record.flags = Some(hex(dmar.flags()));
    for structure in dmar.structures() {
        match structure {
            RemappingStructure::Drhd(unit) => {
                let base = hex(unit.register_base);
                let linux = record.linux.iter().find(|registers| registers.base == base);
                record.units.push(Unit {
                    segment: hex(unit.segment),
                    linux: linux.cloned(),
                    base,
                    size: hex(unit.size),
                    flags: hex(unit.flags),
                    include_pci_all: unit.flags & INCLUDE_PCI_ALL != 0,
                });
            }
            RemappingStructure::Rmrr(region) => record.rmrrs.push(Rmrr {
                segment: hex(region.segment),
                base: hex(region.base),
                limit: hex(region.limit),
            }),
            _ => {}
        }
    }
}

/// The units that Linux's VT-d driver lists in sysfs.
fn sysfs(root: &Path) -> Result<Vec<Registers>> {
    let mut units = Vec::new();
    for name in sys::list(root, IOMMUS)?.unwrap_or_default() {
        let dir = format!("{IOMMUS}/{name}/intel-iommu");
        if !sys::exists(root, &dir)? {
            continue;
        }
        let field = |field: &str| {
            let path = format!("{dir}/{field}");
            sys::text(root, &path)?.with_context(|| format!("there's no {path}"))
        };
        units.push(Registers {
            base: number(&field("address")?)?,
            version: field("version")?,
            cap: number(&field("cap")?)?,
            ecap: number(&field("ecap")?)?,
            name,
        });
    }
    Ok(units)
}

/// A number that Linux printed in hexadecimal without "0x", as a record writes it.
fn number(text: &str) -> Result<String> {
    let value =
        u64::from_str_radix(text, 16).with_context(|| format!("{text:?} isn't hexadecimal"))?;
    Ok(hex(value))
}
