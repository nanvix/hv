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
//! points, and an EFI memory map that mirrors the e820 map, which Linux's KASLR reads instead of
//! it. The boot parameters' `efi_info` points at both, and the root's command line turns runtime
//! services off (`efi=noruntime`).
//!
//! The tables lie in the firmware block, which the e820 map reserves: the system table, the
//! firmware vendor's name, the configuration table, and the memory map, in that order.

use hv_abi_verus::boot::memory_type;
use vstd::prelude::*;

use super::e820::{Kind, Region};
use super::layout::PAGE;
use crate::bytes::{write_u32, write_u64};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;
#[cfg(verus_only)]
use super::e820::{self, MAX_ENTRIES};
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

/// Where the memory map lies: right after the configuration table.
pub const MEMMAP: usize = CONFIG_END;

/// The size of a memory descriptor (`efi_memory_desc_t`).
pub const DESC_SIZE: usize = 40;

/// The most descriptors that the memory map holds. Linux maps the map early with x86's
/// `early_memremap`, which maps at most 64 pages (`NR_FIX_BTMAPS`), and the map starts [`MEMMAP`]
/// bytes into the page that the tables start on: 6,548 descriptors end within those 64 pages.
pub const MAX_DESCRIPTORS: usize = 6548;

/// `EFI_MEMORY_WB`: the memory can be cached write-back.
pub const MEMORY_WB: u64 = 0x8;

/// `EFI_MEMORY_SP`: the memory is for specific uses, and the kernel's allocator leaves it alone.
pub const MEMORY_SP: u64 = 0x4_0000;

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

/// Where the system table and the memory map are, as the boot parameters' `efi_info` tells the
/// root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Info {
    pub systab: u64,
    pub memmap: u64,
    /// The memory map's size in bytes.
    pub memmap_size: u32,
}

/// The bytes that the tables take, with a memory map of `entries` descriptors.
pub fn size(entries: usize) -> (r: usize)
    requires
        entries <= MAX_ENTRIES,
    ensures
        r == MEMMAP + entries * DESC_SIZE,
{
    proof {
        proofs::lemma_offsets(entries as int, entries as int);
    }
    MEMMAP + entries * DESC_SIZE
}

/// The EFI memory type of an e820 kind: the reverse of the EFI stub's mapping.
fn efi_type(kind: Kind) -> (r: u32)
    ensures
        r == spec::efi_type(kind),
{
    match kind {
        Kind::Ram => memory_type::CONVENTIONAL.0,
        Kind::Reserved => memory_type::RESERVED.0,
        Kind::Acpi => memory_type::ACPI_RECLAIM.0,
        Kind::Nvs => memory_type::ACPI_NVS.0,
        Kind::Unusable => memory_type::UNUSABLE.0,
        Kind::Pmem => memory_type::PERSISTENT.0,
        Kind::SoftReserved => memory_type::CONVENTIONAL.0,
    }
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

/// Writes `map`, whose regions are page-aligned, as consecutive memory descriptors at [`MEMMAP`]
/// in `b`.
fn write_memmap(b: &mut [u8], map: &[Region])
    requires
        map.len() <= MAX_ENTRIES,
        MEMMAP + map.len() * DESC_SIZE <= old(b).len(),
        e820::spec::sorted(map@),
        spec::paged(map@),
    ensures
        unchanged(old(b)@, final(b)@, MEMMAP as int, map.len() * DESC_SIZE),
        forall|j: int|
            0 <= j < map.len() ==> #[trigger] spec::desc(
                final(b)@,
                MEMMAP + j * DESC_SIZE,
                map@[j],
            ),
{
    let ghost start = b@;
    let mut j = 0;
    while j < map.len()
        invariant
            j <= map.len() <= MAX_ENTRIES,
            MEMMAP + map.len() * DESC_SIZE <= b.len(),
            e820::spec::sorted(map@),
            spec::paged(map@),
            unchanged(start, b@, MEMMAP as int, j * DESC_SIZE),
            forall|k: int|
                0 <= k < j ==> #[trigger] spec::desc(b@, MEMMAP + k * DESC_SIZE, map@[k]),
        decreases map.len() - j,
    {
        proof {
            proofs::lemma_offsets(j as int, map.len() as int);
        }
        let at = MEMMAP + j * DESC_SIZE;
        let region = map[j];
        let ghost before = b@;
        write_u32(b, at, efi_type(region.kind));
        write_u32(b, at + 4, 0);
        write_u64(b, at + 8, region.start);
        write_u64(b, at + 16, 0);
        write_u64(b, at + 24, (region.end - region.start) / PAGE);
        write_u64(
            b,
            at + 32,
            match region.kind {
                Kind::Ram => MEMORY_WB,
                Kind::SoftReserved => MEMORY_WB | MEMORY_SP,
                _ => 0,
            },
        );
        proof {
            assert(unchanged(before, b@, at as int, DESC_SIZE as int));
            assert forall|k: int| 0 <= k < j implies #[trigger] spec::desc(
                b@,
                MEMMAP + k * DESC_SIZE,
                map@[k],
            ) by {
                proofs::lemma_offsets(k, j as int);
                proofs::lemma_desc_unchanged(
                    before,
                    b@,
                    at as int,
                    MEMMAP + k * DESC_SIZE,
                    map@[k],
                );
            }
        }
        j += 1;
    }
}

/// Writes the system table, the vendor's name, the configuration table that lists `tables`, and
/// the memory map of `map`, whose regions are page-aligned, into `b`, which is all zeros and lies
/// at the page-aligned physical address `base`. Returns where the system table and the memory map
/// are; the map ends within 64 pages of the start of its first page, as Linux needs to map it early.
pub fn write(b: &mut [u8], base: u64, tables: Tables, map: &[Region]) -> (info: Info)
    requires
        map.len() <= MAX_DESCRIPTORS,
        old(b)@.len() == MEMMAP + map.len() * DESC_SIZE,
        forall|i: int| 0 <= i < old(b)@.len() ==> #[trigger] old(b)@[i] == 0,
        base % PAGE == 0,
        base + MEMMAP + map.len() * DESC_SIZE <= u64::MAX,
        e820::spec::sorted(map@),
        spec::paged(map@),
    ensures
        spec::valid(final(b)@, base, tables, map@),
        info == spec::info(base, map@.len()),
        (base + MEMMAP) % 0x1000 + map@.len() * DESC_SIZE <= 0x4_0000,
{
    proof {
        proofs::lemma_offsets(map.len() as int, map.len() as int);
        proofs::lemma_early(base as int, map.len() as int);
    }
    write_systab(b, base, tables);
    write_memmap(b, map);
    Info { systab: base, memmap: base + MEMMAP as u64, memmap_size: (map.len() * DESC_SIZE) as u32 }
}

} // verus!
