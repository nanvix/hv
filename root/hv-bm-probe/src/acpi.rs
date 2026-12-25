// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The firmware's ACPI tables, as Linux lists them in /sys/firmware/acpi/tables: every table raw,
//! those that firmware loads at run time (`dynamic/`) included, and what hv's checks read of them,
//! decoded by hv-acpi's own parsers: each table's header and checksum, the FADT's sleep registers,
//! SMI command port, and hardware-reduced flag, the FACS's S4BIOS support, each WSMT's protection
//! flags, and the MADT's processors with their x2APIC IDs. The MSDM holds the machine's Windows
//! product key, so its file keeps only its header, and no hv check reads the rest.
//!
//! Linux doesn't list the RSDP, the RSDT, or the XSDT, so the probe reads them where hv does: in
//! the memory map's ACPI regions (`regions`), from the RSDP that UEFI's configuration table gives.
//! It records hv-acpi's own verdict on each of them and on each table that they list, there:
//! whether it lies whole in a region and sums to zero. It records each of the three raw only if
//! hv-acpi takes it for what it's named after, since a wrong pointer or length leads elsewhere in
//! firmware's memory, where the MSDM may lie.

mod regions;
#[cfg(test)]
pub mod tests;

use std::fs;
use std::io::ErrorKind;

use anyhow::{Context, Result};
use hv_acpi::fadt::{self, Fadt};
use hv_acpi::gas::GenericAddress;
use hv_acpi::madt::{self, Madt, MadtEntry};
use hv_acpi::root_view::{self, AcpiMemory};
use hv_acpi::rsdp::{Rsdp, V1_LEN, V2_LEN};
use hv_acpi::rsdt::Rsdt;
use hv_acpi::sdt::{self, HEADER_LEN, SdtHeader};
use hv_acpi::wsmt::{self, Wsmt};
use hv_acpi::xsdt::Xsdt;
use serde::Serialize;

use crate::Ctx;
use crate::sys;
use regions::Region;
pub use regions::Regions;

/// Where Linux lists the tables, each in a file named by its signature, with an instance number
/// if more than one table has the signature.
const TABLES: &str = "/sys/firmware/acpi/tables";

/// UEFI's configuration table entries that Linux lists, among them `ACPI20=`: the RSDP with ACPI
/// 2.0's GUID, which is the one that hvloader hands hv.
const SYSTAB: &str = "/sys/firmware/efi/systab";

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
    /// Every WSMT that Linux lists: hv takes the flags that they share.
    wsmt: Vec<Decoded<WsmtFields>>,
    /// The RSDP that hv reads, if UEFI's configuration table gives one.
    rsdp: Option<Placed>,
    /// The memory map's ACPI regions, which hv reads the tables from.
    regions: Vec<Region>,
    /// Why the probe didn't read the regions, if it didn't: then it gives no verdicts.
    regions_error: Option<String>,
    /// The XSDT and the RSDT that the RSDP points at, each with the tables that it lists.
    roots: Vec<Root>,
}

/// A structure's address, and hv-acpi's verdict on it in the ACPI regions: "ok", or the error that
/// hv-acpi's check gives it there, which a lookup of hv's that reaches it stops at.
#[derive(Serialize)]
struct Placed {
    address: String,
    verdict: Option<String>,
}

/// A root table, and the tables that it lists, in its order.
#[derive(Serialize)]
struct Root {
    signature: &'static str,
    #[serde(flatten)]
    placed: Placed,
    /// Whether an MSDM starts in the table past its header, so that the probe records neither the
    /// table's bytes nor its entries, which would spell out the MSDM's body.
    redacted: bool,
    /// How many tables it lists, if hv-acpi takes it: `tables` holds the first `MAX_LISTED`.
    entries: Option<usize>,
    tables: Vec<Listed>,
}

/// The most tables of a root table that the probe records. Firmware's root tables list tens, and
/// one whose wrong length still sums to zero could list millions.
const MAX_LISTED: usize = 1024;

/// A table that a root table lists.
#[derive(Serialize)]
struct Listed {
    #[serde(flatten)]
    placed: Placed,
    /// The table's signature, if hv-acpi takes the table: bytes that it refuses may be another
    /// table's body, such as the MSDM's.
    signature: Option<String>,
    /// For a FADT, hv-acpi's verdict on the DSDT and the FACS that it points at.
    targets: Option<String>,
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

/// A WSMT's protection flags.
#[derive(Serialize)]
struct WsmtFields {
    flags: String,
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

/// Writes acpi/<file>.bin for every table that Linux lists, and acpi.json, into an emptied acpi/:
/// no dump from an earlier run in the same `--out` outlives this run's.
pub fn collect(ctx: &Ctx) -> Result<()> {
    ctx.out.clear("acpi")?;
    let listed = (files(ctx, TABLES)?)
        .with_context(|| format!("{TABLES} doesn't exist: Linux found no ACPI tables"))?;
    let dynamic = files(ctx, &format!("{TABLES}/dynamic"))?.unwrap_or_default();
    let dynamic = dynamic.into_iter().map(|file| format!("dynamic/{file}"));
    let (mut tables, mut wsmt) = (Vec::new(), Vec::new());
    for file in listed.into_iter().chain(dynamic) {
        let mut bytes = sys::read(&ctx.root, &format!("{TABLES}/{file}"))?
            .with_context(|| format!("the ACPI table {file} disappeared"))?;
        let table = header(file, &bytes);
        redact(&mut bytes);
        ctx.out.bytes(&format!("acpi/{}.bin", table.file), &bytes)?;
        tables.push(table);
        if bytes.starts_with(&wsmt::SIGNATURE) {
            let fields = |w: Wsmt| WsmtFields {
                flags: hex(w.flags),
            };
            wsmt.push(decode(Wsmt::parse(&bytes).map(fields)));
        }
    }
    let fadt = table(ctx, &fadt::SIGNATURE)?;
    let madt = table(ctx, &madt::SIGNATURE)?;
    let regions = Regions::read(ctx)?;
    let (rsdp, roots) = match rsdp_address(ctx)? {
        Some(address) if regions.error.is_none() => {
            let (rsdp, roots) = locate(ctx, &regions, address)?;
            (Some(rsdp), roots)
        }
        Some(address) => (Some(placed(address, None)), Vec::new()),
        None => (None, Vec::new()),
    };
    let acpi = Acpi {
        tables,
        fadt: fadt.map(|bytes| decode(Fadt::parse(&bytes).map(|f| fadt_fields(&f)))),
        facs: table(ctx, b"FACS")?.map(|bytes| facs(&bytes)),
        madt: madt.map(|bytes| decode(Madt::parse(&bytes).map(|m| madt_fields(&m)))),
        wsmt,
        rsdp,
        regions: regions.regions,
        regions_error: regions.error,
        roots,
    };
    ctx.out.json("acpi.json", &acpi)
}

/// The RSDP's address that hvloader hands hv, from Linux's copy of UEFI's configuration table:
/// `None` without one.
pub fn rsdp_address(ctx: &Ctx) -> Result<Option<u64>> {
    let Some(systab) = sys::text(&ctx.root, SYSTAB)? else {
        return Ok(None);
    };
    let Some(value) = systab.lines().find_map(|line| line.strip_prefix("ACPI20=")) else {
        return Ok(None);
    };
    let digits = value.strip_prefix("0x").unwrap_or(value);
    let address = u64::from_str_radix(digits, 16)
        .with_context(|| format!("{SYSTAB}'s ACPI20 isn't an address: {value}"))?;
    Ok(Some(address))
}

/// The RSDP at `address` in `regions`, and the root tables that it points at, each with hv-acpi's
/// verdict. The RSDP goes to acpi/ if hv-acpi takes it, with its own length.
fn locate(ctx: &Ctx, regions: &Regions, address: u64) -> Result<(Placed, Vec<Root>)> {
    let bytes = regions.bytes_at(address);
    let rsdp = bytes.ok_or(hv_acpi::Error::Address).and_then(Rsdp::parse);
    let mut roots = Vec::new();
    if let (Some(bytes), Ok(rsdp)) = (bytes, &rsdp) {
        let length = if rsdp.revision < 2 { V1_LEN } else { V2_LEN };
        ctx.out.bytes("acpi/RSDP.bin", &bytes[..length])?;
        if let Some(xsdt) = rsdp.xsdt_address.filter(|&xsdt| xsdt != 0) {
            roots.push(root(ctx, regions, "XSDT", xsdt)?);
        }
        if rsdp.rsdt_address != 0 {
            roots.push(root(ctx, regions, "RSDT", u64::from(rsdp.rsdt_address))?);
        }
    }
    Ok((placed(address, Some(rsdp.map(|_| ()))), roots))
}

/// The root table with `signature` at `address` in `regions`, and the tables that it lists. Both
/// go to acpi/ if hv-acpi takes it for that root table, unless an MSDM starts in it past its
/// header: a wrong length that still sums to zero can run over one.
fn root(ctx: &Ctx, regions: &Regions, signature: &'static str, address: u64) -> Result<Root> {
    let table = root_view::table(regions, address);
    let entries: Result<(Vec<u64>, usize), hv_acpi::Error> = table.and_then(|t| match signature {
        "XSDT" => {
            Xsdt::parse(t).map(|x| (x.entries().take(MAX_LISTED).collect(), x.entries().count()))
        }
        _ => Rsdt::parse(t).map(|r| (r.entries().take(MAX_LISTED).collect(), r.entries().count())),
    });
    let (verdict, count) = match &entries {
        Ok((_, count)) => (Ok(()), Some(*count)),
        Err(error) => (Err(*error), None),
    };
    let redacted = table.is_ok_and(|t| holds_redacted(&t[HEADER_LEN..]));
    let mut tables = Vec::new();
    if let (Ok(table), Ok((entries, _)), false) = (table, &entries, redacted) {
        ctx.out.bytes(&format!("acpi/{signature}.bin"), table)?;
        tables = (entries.iter())
            .map(|&address| listed(regions, address))
            .collect();
    }
    Ok(Root {
        signature,
        placed: placed(address, Some(verdict)),
        redacted,
        entries: count,
        tables,
    })
}

/// The table at `address` in `regions`, which a root table lists.
fn listed(regions: &Regions, address: u64) -> Listed {
    let table = root_view::table(regions, address);
    let signature = (table.ok()).map(|t| String::from_utf8_lossy(&t[..4]).into_owned());
    let targets = (table.as_ref().ok())
        .filter(|t| t.starts_with(&fadt::SIGNATURE))
        .map(|t| verdict(root_view::fadt::check(regions, t)));
    Listed {
        placed: placed(address, Some(table.map(|_| ()))),
        signature,
        targets,
    }
}

/// A structure at `address`, with hv-acpi's verdict on it, if the probe has one.
fn placed(address: u64, result: Option<Result<(), hv_acpi::Error>>) -> Placed {
    Placed {
        address: hex(address),
        verdict: result.map(verdict),
    }
}

/// "ok", or the error with which hv-acpi refuses a structure.
fn verdict(result: Result<(), hv_acpi::Error>) -> String {
    match result {
        Ok(()) => "ok".to_owned(),
        Err(error) => format!("{error:?}"),
    }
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

/// Zeroes all but the header of `bytes` if they start with a table whose body the probe doesn't
/// record (`REDACTED`).
fn redact(bytes: &mut [u8]) {
    if holds_redacted(&bytes[..bytes.len().min(4)]) {
        let header = HEADER_LEN.min(bytes.len());
        bytes[header..].fill(0);
    }
}

/// Whether a table whose body the probe doesn't record (`REDACTED`) starts anywhere in `bytes`.
fn holds_redacted(bytes: &[u8]) -> bool {
    (REDACTED.iter()).any(|s| bytes.windows(s.len()).any(|w| w == s.as_bytes()))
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
