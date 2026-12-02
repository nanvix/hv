// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's stand-in for the firmware's EFI system table, through which the root finds the SMBIOS
//! entry points.
//!
//! On a UEFI machine, Linux finds SMBIOS through the EFI configuration table, and otherwise scans
//! the legacy BIOS area, which UEFI firmware needn't fill in. The firmware's own system table
//! leads to its runtime services, which the root can't have: hv owns the machine from
//! ExitBootServices on. So hv hands the root a system table of its own, without runtime or boot
//! services, whose configuration table lists the root's RSDP and the firmware's SMBIOS entry
//! points; the root's command line turns runtime services off (`efi=noruntime`).
//!
//! The tables lie in the firmware block, which the e820 map reserves: the system table, the
//! firmware vendor's name, and the configuration table, in that order.

use vstd::prelude::*;

use crate::bytes::{write_u32, write_u64};

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;
#[cfg(verus_only)]
use crate::bytes::spec::unchanged;

verus! {

/// `EFI_SYSTEM_TABLE_SIGNATURE`, "IBI SYST".
pub const SIGNATURE: u64 = 0x5453_5953_2049_4249;

/// The system table's revision: UEFI 2.10.
pub const REVISION: u32 = 0x2_0064;

/// The size of the system table (`efi_system_table_64_t`).
pub const SYSTAB_SIZE: usize = 0x78;

// The offsets of the system table's fields that hv fills in, named as in `efi_table_hdr_t` and
// `efi_system_table_64_t`; the others, `runtime` and `boottime` among them, are 0.
pub const HDR_REVISION: usize = 0x08;

pub const HDR_HEADERSIZE: usize = 0x0c;

pub const FW_VENDOR: usize = 0x18;

pub const NR_TABLES: usize = 0x68;

pub const TABLES: usize = 0x70;

/// Where the firmware vendor's name lies: right after the system table.
pub const VENDOR: usize = 0x78;

/// The firmware vendor's name: "hv" in UCS-2, then its NUL, as a little-endian `u64`.
pub const VENDOR_NAME: u64 = 0x0076_0068;

/// Where the configuration table lies.
pub const CONFIG: usize = 0x80;

/// The size of a configuration table entry (`efi_config_table_64_t`): a GUID and an address.
pub const CONFIG_ENTRY: usize = 24;

/// The end of the configuration table, with room for three entries.
pub const CONFIG_END: usize = 0xc8;

/// A GUID, as the two little-endian `u64`s of its bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Guid {
    pub lo: u64,
    pub hi: u64,
}

/// `ACPI_20_TABLE_GUID`, 8868e871-e4f1-11d3-bc22-0080c73c8881.
pub const ACPI_20_TABLE_GUID: Guid = Guid { lo: 0x11d3_e4f1_8868_e871, hi: 0x8188_3cc7_8000_22bc };

/// `SMBIOS3_TABLE_GUID`, f2fd1544-9794-4a2c-992e-e5bbcf20e394.
pub const SMBIOS3_TABLE_GUID: Guid = Guid { lo: 0x4a2c_9794_f2fd_1544, hi: 0x94e3_20cf_bbe5_2e99 };

/// `SMBIOS_TABLE_GUID`, eb9d2d31-2d88-11d3-9a16-0090273fc14d.
pub const SMBIOS_TABLE_GUID: Guid = Guid { lo: 0x11d3_2d88_eb9d_2d31, hi: 0x4dc1_3f27_9000_169a };

/// The tables that the configuration table lists, by physical address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tables {
    /// The root's RSDP.
    pub acpi_rsdp: u64,
    /// The firmware's SMBIOS 3 entry point (`_SM3_`), or 0 for none.
    pub smbios3: u64,
    /// The firmware's SMBIOS 2 entry point (`_SM_`), or 0 for none.
    pub smbios: u64,
}

/// Writes the configuration table entry at `at` in `b`: `guid`, then the address `table`.
fn write_table(b: &mut [u8], at: usize, guid: Guid, table: u64)
    requires
        at + CONFIG_ENTRY <= old(b).len(),
    ensures
        spec::entry(final(b)@, at as int, guid, table),
        unchanged(old(b)@, final(b)@, at as int, CONFIG_ENTRY as int),
{
    write_u64(b, at, guid.lo);
    write_u64(b, at + 8, guid.hi);
    write_u64(b, at + 16, table);
}

/// Writes the system table, whose configuration table has `count` entries, and the vendor's name
/// at the start of `b`, whose first [`CONFIG`] bytes are zeros and which lies at the physical
/// address `base`.
fn write_header(b: &mut [u8], base: u64, count: u64)
    requires
        CONFIG <= old(b).len(),
        forall|i: int| 0 <= i < CONFIG ==> #[trigger] old(b)@[i] == 0,
        base + CONFIG <= u64::MAX,
    ensures
        spec::header(final(b)@, base, count),
        unchanged(old(b)@, final(b)@, 0, CONFIG as int),
{
    write_u64(b, 0, SIGNATURE);
    write_u32(b, HDR_REVISION, REVISION);
    write_u32(b, HDR_HEADERSIZE, SYSTAB_SIZE as u32);
    write_u64(b, FW_VENDOR, base + VENDOR as u64);
    write_u64(b, NR_TABLES, count);
    write_u64(b, TABLES, base + CONFIG as u64);
    write_u64(b, VENDOR, VENDOR_NAME);
}

/// Writes the configuration table that lists `tables` at [`CONFIG`] in `b`.
fn write_config(b: &mut [u8], tables: Tables)
    requires
        CONFIG_END <= old(b).len(),
    ensures
        spec::config(final(b)@, tables),
        unchanged(old(b)@, final(b)@, CONFIG as int, (CONFIG_END - CONFIG) as int),
{
    write_table(b, CONFIG, ACPI_20_TABLE_GUID, tables.acpi_rsdp);
    if tables.smbios3 != 0 {
        write_table(b, CONFIG + CONFIG_ENTRY, SMBIOS3_TABLE_GUID, tables.smbios3);
    }
    if tables.smbios != 0 {
        let at = if tables.smbios3 != 0 {
            CONFIG + 2 * CONFIG_ENTRY
        } else {
            CONFIG + CONFIG_ENTRY
        };
        write_table(b, at, SMBIOS_TABLE_GUID, tables.smbios);
    }
}

/// Writes the system table, the vendor's name, and the configuration table that lists `tables`
/// at the start of `b`, whose first [`CONFIG_END`] bytes are zeros and which lies at the physical
/// address `base`. Leaves the other bytes alone.
pub fn write_systab(b: &mut [u8], base: u64, tables: Tables)
    requires
        CONFIG_END <= old(b).len(),
        forall|i: int| 0 <= i < CONFIG_END ==> #[trigger] old(b)@[i] == 0,
        base + CONFIG_END <= u64::MAX,
    ensures
        spec::systab(final(b)@, base, tables),
        unchanged(old(b)@, final(b)@, 0, CONFIG_END as int),
{
    let count: u64 = if tables.smbios3 != 0 && tables.smbios != 0 {
        3
    } else if tables.smbios3 != 0 || tables.smbios != 0 {
        2
    } else {
        1
    };
    write_header(b, base, count);
    let ghost written = b@;
    write_config(b, tables);
    proof {
        // The configuration table lies past the header, so the header's fields stay.
        let (at, n) = (CONFIG as int, (CONFIG_END - CONFIG) as int);
        crate::bytes::proofs::lemma_unchanged_u64(written, b@, at, n, 0);
        crate::bytes::proofs::lemma_unchanged_u32(written, b@, at, n, HDR_REVISION as int);
        crate::bytes::proofs::lemma_unchanged_u32(written, b@, at, n, HDR_HEADERSIZE as int);
        crate::bytes::proofs::lemma_unchanged_u64(written, b@, at, n, FW_VENDOR as int);
        crate::bytes::proofs::lemma_unchanged_u64(written, b@, at, n, NR_TABLES as int);
        crate::bytes::proofs::lemma_unchanged_u64(written, b@, at, n, TABLES as int);
        crate::bytes::proofs::lemma_unchanged_u64(written, b@, at, n, VENDOR as int);
    }
}

} // verus!
