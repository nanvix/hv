// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The firmware's ACPI tables, as Linux lists them in /sys/firmware/acpi/tables: every table raw,
//! those that firmware loads at run time (`dynamic/`) included, and what hv's checks read of them,
//! decoded by hv-acpi's own parsers: each table's header and checksum, the FADT's sleep registers,
//! SMI command port, and hardware-reduced flag, the FACS's S4BIOS support, and the MADT's
//! processors with their x2APIC IDs. Linux doesn't list the RSDP, the RSDT, or the XSDT. The MSDM
//! holds the machine's Windows product key, so its file keeps only its header, and no hv check
//! reads the rest.

#[cfg(test)]
mod tests;

use std::fs;
use std::io::ErrorKind;

use anyhow::{Context, Result};
use hv_acpi::fadt::{self, Fadt};
use hv_acpi::gas::GenericAddress;
use hv_acpi::madt::{self, Madt, MadtEntry};
use hv_acpi::sdt::{self, HEADER_LEN, SdtHeader};
use serde::Serialize;

use crate::Ctx;
use crate::sys;

/// Where Linux lists the tables, each in a file named by its signature, with an instance number
/// if more than one table has the signature.
const TABLES: &str = "/sys/firmware/acpi/tables";

/// The tables whose files keep only their headers, with the rest zeroed: the MSDM, whose body is
/// the machine's Windows product key.
const REDACTED: [&str; 1] = ["MSDM"];

/// The FACS's `Flags` (ACPI 6.5 Table 5.14), and its bit that says the firmware supports S4BIOS.
const FACS_FLAGS: usize = 20;
const S4BIOS_F: u32 = 1 << 0;

/// The tables' record, acpi.json.
#[derive(Serialize)]
struct Acpi {
    tables: Vec<Table>,
    fadt: Option<Decoded<FadtFields>>,
    facs: Option<Facs>,
    madt: Option<Decoded<MadtFields>>,
}

/// A table's file and header.
#[derive(Serialize)]
struct Table {
    /// Its file under acpi/, as Linux names it.
    file: String,
    signature: String,
    /// The header's length, and how many bytes Linux gave.
    length: Option<u32>,
    size: usize,
    oem_id: Option<String>,
    oem_table_id: Option<String>,
    /// Whether its bytes sum to zero, before any redaction; null for the FACS, which has no
    /// checksum.
    checksum_ok: Option<bool>,
    /// Whether its file keeps only its header (`REDACTED`).
    redacted: bool,
}

/// A table's fields as hv-acpi decodes them, or why hv-acpi rejects it.
#[derive(Serialize)]
#[serde(untagged)]
enum Decoded<T> {
    Fields(T),
    Error { error: String },
}

/// The FADT's fields that hv's checks read, register values as hex.
#[derive(Serialize)]
struct FadtFields {
    revision: u8,
    flags: String,
    hw_reduced: bool,
    smi_cmd: String,
    s4bios_req: String,
    pm1a_cnt_blk: String,
    pm1b_cnt_blk: String,
    pm1_cnt_len: u8,
    x_pm1a_cnt_blk: Option<Gas>,
    x_pm1b_cnt_blk: Option<Gas>,
    sleep_control_reg: Option<Gas>,
    sleep_status_reg: Option<Gas>,
    dsdt: String,
    x_dsdt: Option<String>,
    firmware_ctrl: String,
    x_firmware_ctrl: Option<String>,
}

/// A Generic Address Structure.
#[derive(Serialize)]
struct Gas {
    space_id: u8,
    bit_width: u8,
    bit_offset: u8,
    access_size: u8,
    address: String,
}

/// The FACS's length and flags, if Linux gave enough bytes for them.
#[derive(Serialize)]
struct Facs {
    length: Option<u32>,
    flags: Option<String>,
    s4bios_f: Option<bool>,
}

/// The MADT's local APIC address and flags, and its processors in table order.
#[derive(Serialize)]
struct MadtFields {
    local_apic_address: String,
    flags: String,
    processors: Vec<Processor>,
}

/// A processor's local APIC (`x2apic` false) or local x2APIC structure.
#[derive(Serialize)]
struct Processor {
    x2apic: bool,
    uid: u32,
    apic_id: u32,
    enabled: bool,
    online_capable: bool,
}

/// Writes acpi/<file>.bin for every table that Linux lists, and acpi.json.
pub fn collect(ctx: &Ctx) -> Result<()> {
    let listed = (files(ctx, TABLES)?)
        .with_context(|| format!("{TABLES} doesn't exist: Linux found no ACPI tables"))?;
    let dynamic = files(ctx, &format!("{TABLES}/dynamic"))?.unwrap_or_default();
    let dynamic = dynamic.into_iter().map(|file| format!("dynamic/{file}"));
    let mut tables = Vec::new();
    for file in listed.into_iter().chain(dynamic) {
        let mut bytes = sys::read(&ctx.root, &format!("{TABLES}/{file}"))?
            .with_context(|| format!("the ACPI table {file} disappeared"))?;
        let table = header(file, &bytes);
        if table.redacted {
            let header = HEADER_LEN.min(bytes.len());
            bytes[header..].fill(0);
        }
        ctx.out.bytes(&format!("acpi/{}.bin", table.file), &bytes)?;
        tables.push(table);
    }
    let fadt = table(ctx, &fadt::SIGNATURE)?;
    let madt = table(ctx, &madt::SIGNATURE)?;
    let acpi = Acpi {
        tables,
        fadt: fadt.map(|bytes| decode(Fadt::parse(&bytes).map(|f| fadt_fields(&f)))),
        facs: table(ctx, b"FACS")?.map(|bytes| facs(&bytes)),
        madt: madt.map(|bytes| decode(Madt::parse(&bytes).map(|m| madt_fields(&m)))),
    };
    ctx.out.json("acpi.json", &acpi)
}

/// The bytes of the first table with `signature` that Linux lists, if it lists one.
pub fn table(ctx: &Ctx, signature: &[u8; 4]) -> Result<Option<Vec<u8>>> {
    let name = String::from_utf8_lossy(signature).into_owned();
    for file in [name.clone(), format!("{name}1")] {
        if let Some(bytes) = sys::read(&ctx.root, &format!("{TABLES}/{file}"))? {
            return Ok(Some(bytes));
        }
    }
    Ok(None)
}

/// The names of the files in `dir`, sorted, if `dir` exists.
fn files(ctx: &Ctx, dir: &str) -> Result<Option<Vec<String>>> {
    let entries = match fs::read_dir(sys::path(&ctx.root, dir)) {
        Ok(entries) => entries,
        Err(error) if error.kind() == ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(error).with_context(|| format!("failed to list {dir}")),
    };
    let mut files = Vec::new();
    for entry in entries {
        let entry = entry.with_context(|| format!("failed to list {dir}"))?;
        let kind = (entry.file_type()).with_context(|| format!("failed to list {dir}"))?;
        if kind.is_file() {
            files.push(entry.file_name().to_string_lossy().into_owned());
        }
    }
    files.sort();
    Ok(Some(files))
}

/// The table in `file`: its header, if its bytes hold one, and its checksum.
fn header(file: String, bytes: &[u8]) -> Table {
    let header = SdtHeader::parse(bytes).ok();
    let signature = String::from_utf8_lossy(&bytes[..bytes.len().min(4)]).into_owned();
    let facs = signature == "FACS";
    let field = |get: fn(&SdtHeader) -> String| header.as_ref().filter(|_| !facs).map(get);
    Table {
        file,
        length: (bytes.len() >= 8).then(|| u32::from_le_bytes(bytes[4..8].try_into().unwrap())),
        size: bytes.len(),
        oem_id: field(|h| text(&h.oem_id)),
        oem_table_id: field(|h| text(&h.oem_table_id)),
        checksum_ok: (!facs && bytes.len() >= HEADER_LEN).then(|| sdt::checksum(bytes) == 0),
        redacted: REDACTED.contains(&signature.as_str()),
        signature,
    }
}

fn decode<T>(parsed: Result<T, hv_acpi::Error>) -> Decoded<T> {
    match parsed {
        Ok(fields) => Decoded::Fields(fields),
        Err(error) => Decoded::Error {
            error: format!("{error:?}"),
        },
    }
}

fn fadt_fields(f: &Fadt) -> FadtFields {
    FadtFields {
        revision: f.header.revision,
        flags: hex(f.flags),
        hw_reduced: f.flags & fadt::HW_REDUCED_ACPI != 0,
        smi_cmd: hex(f.smi_cmd),
        s4bios_req: hex(f.s4bios_req),
        pm1a_cnt_blk: hex(f.pm1a_cnt_blk),
        pm1b_cnt_blk: hex(f.pm1b_cnt_blk),
        pm1_cnt_len: f.pm1_cnt_len,
        x_pm1a_cnt_blk: f.x_pm1a_cnt_blk.map(gas),
        x_pm1b_cnt_blk: f.x_pm1b_cnt_blk.map(gas),
        sleep_control_reg: f.sleep_control_reg.map(gas),
        sleep_status_reg: f.sleep_status_reg.map(gas),
        dsdt: hex(f.dsdt),
        x_dsdt: f.x_dsdt.map(hex),
        firmware_ctrl: hex(f.firmware_ctrl),
        x_firmware_ctrl: f.x_firmware_ctrl.map(hex),
    }
}

fn gas(g: GenericAddress) -> Gas {
    Gas {
        space_id: g.space_id,
        bit_width: g.bit_width,
        bit_offset: g.bit_offset,
        access_size: g.access_size,
        address: hex(g.address),
    }
}

/// The FACS, which has no checksum, and whose length field, unlike other tables', counts from its
/// start too.
fn facs(bytes: &[u8]) -> Facs {
    let u32_at = |off: usize| {
        let field = bytes.get(off..off + 4)?;
        Some(u32::from_le_bytes(field.try_into().unwrap()))
    };
    let flags = u32_at(FACS_FLAGS);
    Facs {
        length: u32_at(4),
        flags: flags.map(hex),
        s4bios_f: flags.map(|flags| flags & S4BIOS_F != 0),
    }
}

fn madt_fields(m: &Madt) -> MadtFields {
    let processor = |x2apic, uid, apic_id, flags: u32| Processor {
        x2apic,
        uid,
        apic_id,
        enabled: flags & madt::ENABLED != 0,
        online_capable: flags & madt::ONLINE_CAPABLE != 0,
    };
    let processors = m
        .entries()
        .filter_map(|entry| match entry {
            MadtEntry::LocalApic {
                processor_uid,
                apic_id,
                flags,
            } => Some(processor(false, processor_uid, u32::from(apic_id), flags)),
            MadtEntry::LocalX2Apic {
                x2apic_id,
                flags,
                processor_uid,
            } => Some(processor(true, processor_uid, x2apic_id, flags)),
            _ => None,
        })
        .collect();
    MadtFields {
        local_apic_address: hex(m.local_apic_address()),
        flags: hex(m.flags()),
        processors,
    }
}

/// A register value, as hex.
fn hex(value: impl Into<u64>) -> String {
    format!("{:#x}", value.into())
}

/// An identifier from a table's header, without the spaces or NULs that pad it.
fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes)
        .trim_end_matches([' ', '\0'])
        .to_owned()
}
