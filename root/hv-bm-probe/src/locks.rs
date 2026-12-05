// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The platform's locks, as hv's lock check reads them (hv-boot's `locks` and its `table`), but on
//! every CPU, where hv reads the lock MSRs on the bootstrap processor alone. locks.json holds each
//! CPU's MSR_BIOS_DONE, whose IA_UNTRUSTED firmware sets on each thread, IA32_MTRRCAP, whose bit 11
//! says that the CPU has SMRR, and SMRR's base and mask, which every CPU must share with the
//! bootstrap processor. hostbridge.json holds the host bridge's IDs, whether hv's table knows them,
//! and the configuration doublewords that the table's locks and TSEG's bounds name; pci-00-00-0.bin
//! holds its configuration space, as Linux reads it.

#[cfg(test)]
mod tests;

use std::collections::BTreeMap;

use anyhow::{Context, Result, bail};
use hv_boot::locks::table::{self, BGSM, LOCKS, MSR_BIOS_DONE, TSEGMB};
use hv_boot::locks::{IA32_SMRR_PHYSBASE, IA32_SMRR_PHYSMASK, Register};
use serde::Serialize;

use crate::out::hex;
use crate::sys::{self, Failures};
use crate::{Ctx, cpu};

/// The host bridge's configuration space: bus 0, device 0, function 0.
const HOST_BRIDGE: &str = "/sys/bus/pci/devices/0000:00:00.0/config";

const IA32_MTRRCAP: u32 = 0xfe;

/// The MSRs that locks.json records of each CPU.
const MSRS: [u32; 4] = [
    MSR_BIOS_DONE,
    IA32_MTRRCAP,
    IA32_SMRR_PHYSBASE,
    IA32_SMRR_PHYSMASK,
];

/// What hostbridge.json says.
#[derive(Serialize)]
struct HostBridge {
    vendor: String,
    device: String,
    /// Whether hv's lock table knows the host bridge, which hv requires.
    known: bool,
    /// The doublewords by their offsets: the IDs', each one that a lock of hv's table names, and
    /// TSEGMB's and BGSM's.
    config: BTreeMap<String, String>,
}

/// Writes locks.json, pci-00-00-0.bin, and hostbridge.json. A CPU whose MSRs can't be read keeps
/// those read before; the collector fails once the records are written, saying what it couldn't
/// read of the CPUs and of the host bridge.
pub fn collect(ctx: &Ctx) -> Result<()> {
    let mut failures = Failures::default();
    let msrs = cpu::msrs(ctx, &MSRS, &mut failures)?;
    ctx.out.json("locks.json", &msrs)?;
    let bridge = host_bridge(ctx);
    match (failures.check(), bridge) {
        (Err(cpus), Err(bridge)) => bail!("{cpus:#}; {bridge:#}"),
        (cpus, bridge) => cpus.and(bridge),
    }
}

/// Writes the host bridge's configuration space to pci-00-00-0.bin, and hostbridge.json. It removes
/// an earlier run's first, so that neither can pass for this run's if this run fails before writing
/// it.
fn host_bridge(ctx: &Ctx) -> Result<()> {
    ctx.out.remove("pci-00-00-0.bin")?;
    ctx.out.remove("hostbridge.json")?;
    let config = config(ctx)?;
    ctx.out.bytes("pci-00-00-0.bin", &config)?;
    let locks = LOCKS.iter().filter_map(|lock| match lock.register {
        Register::Config(offset) => Some(offset),
        Register::Msr(_) => None,
    });
    let mut doublewords = BTreeMap::new();
    for offset in [0, TSEGMB, BGSM].into_iter().chain(locks) {
        doublewords.insert(offset, doubleword(&config, offset)?);
    }
    let (vendor, device) = (doublewords[&0] as u16, (doublewords[&0] >> 16) as u16);
    let host_bridge = HostBridge {
        vendor: format!("{vendor:04x}"),
        device: format!("{device:04x}"),
        known: table::known(vendor, device),
        config: doublewords
            .into_iter()
            .map(|(offset, value)| (hex(offset), hex(value)))
            .collect(),
    };
    ctx.out.json("hostbridge.json", &host_bridge)
}

/// The host bridge's configuration space, as Linux reads it.
pub(crate) fn config(ctx: &Ctx) -> Result<Vec<u8>> {
    let config = sys::read(&ctx.root, HOST_BRIDGE)?;
    config.with_context(|| format!("there's no {HOST_BRIDGE}"))
}

/// The doubleword at `offset` of the host bridge's configuration space `config`.
pub(crate) fn doubleword(config: &[u8], offset: u8) -> Result<u32> {
    let at = usize::from(offset);
    let Some(&[a, b, c, d]) = config.get(at..at + 4) else {
        bail!(
            "{HOST_BRIDGE} has {} bytes, which end before {offset:#x}",
            config.len()
        );
    };
    Ok(u32::from_le_bytes([a, b, c, d]))
}
