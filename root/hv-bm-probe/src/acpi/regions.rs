// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The firmware's ACPI regions, which hv reads the tables from: the ranges that the firmware's
//! memory map types as ACPI tables or ACPI non-volatile storage. Linux keeps that map in
//! /sys/firmware/memmap, where the EFI stub converted UEFI's ACPI reclaim and NVS memory to those
//! types, merging adjacent ranges of one type: a table that crosses from one UEFI descriptor into
//! the next reads whole here, though hv would find it truncated, and hvloader's record holds the
//! UEFI map itself. The probe reads each region whole, read-only, through /dev/mem, which Linux
//! allows there only with `iomem=relaxed` on its command line, and reads nothing else of physical
//! memory.

use std::fs::{self, File};
use std::io::ErrorKind;
use std::os::unix::fs::FileExt;

use anyhow::{Context, Result};
use hv_acpi::root_view::AcpiMemory;
use serde::Serialize;

use super::hex;
use crate::Ctx;
use crate::sys;

/// Where Linux lists the firmware's memory map: a directory per range, with the addresses of its
/// first and last bytes, and its type.
const MEMMAP: &str = "/sys/firmware/memmap";

/// The memory map's types of the regions that hv reads the tables from.
const ACPI_TYPES: [&str; 2] = ["ACPI Tables", "ACPI Non-volatile Storage"];

/// Physical memory.
const DEV_MEM: &str = "/dev/mem";

/// The largest region that the probe reads: firmware's tables need far less, and a broken memory
/// map mustn't make the probe read gigabytes.
const MAX_REGION: u64 = 64 << 20;

/// An ACPI region of the memory map.
#[derive(Serialize)]
pub struct Region {
    pub start: String,
    /// Its end, exclusive.
    pub end: String,
    #[serde(rename = "type")]
    pub kind: &'static str,
}

/// The ACPI regions, and their bytes, unless the probe couldn't read them all.
pub struct Regions {
    pub regions: Vec<Region>,
    /// Why the probe didn't read the regions, if it didn't: then it reads none.
    pub error: Option<String>,
    bytes: Vec<(u64, Vec<u8>)>,
}

impl Regions {
    /// The memory map's ACPI regions, read through /dev/mem.
    pub fn read(ctx: &Ctx) -> Result<Regions> {
        let Some(ranges) = acpi_ranges(ctx)? else {
            return Ok(Regions {
                regions: Vec::new(),
                error: Some(format!(
                    "{MEMMAP} doesn't exist: Linux keeps no firmware memory map"
                )),
                bytes: Vec::new(),
            });
        };
        let (bytes, error) = match read_all(ctx, &ranges) {
            Ok(bytes) => (bytes, None),
            Err(error) => (Vec::new(), Some(format!("{error:#}"))),
        };
        let region = |&(start, end, kind)| Region {
            start: hex(start),
            end: hex(end),
            kind,
        };
        Ok(Regions {
            regions: ranges.iter().map(region).collect(),
            error,
            bytes,
        })
    }
}

/// The bytes from `address` to the end of the region that holds it, as hv reads them: none at
/// address 0, as in hv.
impl AcpiMemory for Regions {
    fn bytes_at(&self, address: u64) -> Option<&[u8]> {
        if address == 0 {
            return None;
        }
        self.bytes.iter().find_map(|(start, bytes)| {
            let off = usize::try_from(address.checked_sub(*start)?).ok()?;
            (off < bytes.len()).then(|| &bytes[off..])
        })
    }
}

/// An ACPI region of the memory map, by start, exclusive end, and type.
type Range = (u64, u64, &'static str);

/// The memory map's ACPI regions, in the map's order; `None` without a memory map.
fn acpi_ranges(ctx: &Ctx) -> Result<Option<Vec<Range>>> {
    let entries = match fs::read_dir(sys::path(&ctx.root, MEMMAP)) {
        Ok(entries) => entries,
        Err(error) if error.kind() == ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(error).with_context(|| format!("failed to list {MEMMAP}")),
    };
    let mut indices = Vec::new();
    for entry in entries {
        let entry = entry.with_context(|| format!("failed to list {MEMMAP}"))?;
        if let Ok(index) = entry.file_name().to_string_lossy().parse::<u32>() {
            indices.push(index);
        }
    }
    indices.sort_unstable();
    let mut ranges = Vec::new();
    for index in indices {
        let field = |name: &str| -> Result<String> {
            let path = format!("{MEMMAP}/{index}/{name}");
            sys::text(&ctx.root, &path)?.with_context(|| format!("{path} doesn't exist"))
        };
        let kind = field("type")?;
        let Some(&kind) = ACPI_TYPES.iter().find(|&&acpi| acpi == kind) else {
            continue;
        };
        let address = |name: &str| -> Result<u64> {
            let text = field(name)?;
            let digits = text.strip_prefix("0x").unwrap_or(&text);
            u64::from_str_radix(digits, 16)
                .with_context(|| format!("{MEMMAP}/{index}/{name} isn't an address: {text}"))
        };
        let (start, last) = (address("start")?, address("end")?);
        anyhow::ensure!(
            start <= last,
            "{MEMMAP}/{index} ends at {last:#x}, before its start, {start:#x}"
        );
        let end = (last.checked_add(1))
            .with_context(|| format!("{MEMMAP}/{index} reaches the end of the address space"))?;
        ranges.push((start, end, kind));
    }
    Ok(Some(ranges))
}

/// The bytes of each of `ranges`, read through /dev/mem; none if one is larger than
/// `MAX_REGION`.
fn read_all(ctx: &Ctx, ranges: &[Range]) -> Result<Vec<(u64, Vec<u8>)>> {
    if let Some((start, end, _)) = ranges
        .iter()
        .find(|(start, end, _)| end - start > MAX_REGION)
    {
        anyhow::bail!("the ACPI region from {start:#x} to {end:#x} is larger than the probe reads");
    }
    if ranges.is_empty() {
        return Ok(Vec::new());
    }
    let mem = File::open(sys::path(&ctx.root, DEV_MEM))
        .with_context(|| format!("failed to open {DEV_MEM}"))?;
    let mut regions = Vec::new();
    for &(start, end, _) in ranges {
        let mut bytes = vec![0; (end - start) as usize];
        mem.read_exact_at(&mut bytes, start)
            .with_context(|| format!("failed to read {DEV_MEM} from {start:#x} to {end:#x}"))?;
        regions.push((start, bytes));
    }
    Ok(regions)
}
