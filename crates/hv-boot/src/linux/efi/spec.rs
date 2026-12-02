// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv's EFI tables hold.

use vstd::prelude::*;

use super::{
    ACPI_20_TABLE_GUID, CONFIG, CONFIG_END, CONFIG_ENTRY, FW_VENDOR, Guid, HDR_HEADERSIZE,
    HDR_REVISION, NR_TABLES, REVISION, SIGNATURE, SMBIOS_TABLE_GUID, SMBIOS3_TABLE_GUID,
    SYSTAB_SIZE, TABLES, Tables, VENDOR, VENDOR_NAME,
};
use crate::bytes::spec::{le_u32, le_u64};

verus! {

/// The configuration table entry at `off` in `b` holds `guid` and the address `table`.
pub open spec fn entry(b: Seq<u8>, off: int, guid: Guid, table: u64) -> bool {
    &&& le_u64(b, off) == guid.lo
    &&& le_u64(b, off + 8) == guid.hi
    &&& le_u64(b, off + 16) == table
}

/// The configuration table's entries: the RSDP's, and one for each SMBIOS entry point that the
/// firmware has.
pub open spec fn count(t: Tables) -> u64 {
    if t.smbios3 != 0 && t.smbios != 0 {
        3
    } else if t.smbios3 != 0 || t.smbios != 0 {
        2
    } else {
        1
    }
}

/// The configuration table in `b` lists the root's RSDP, then the firmware's SMBIOS 3 entry point
/// if it has one, then its SMBIOS 2 entry point if it has one.
pub open spec fn config(b: Seq<u8>, t: Tables) -> bool {
    let smbios = if t.smbios3 != 0 {
        CONFIG + 2 * CONFIG_ENTRY
    } else {
        CONFIG + CONFIG_ENTRY
    };
    &&& entry(b, CONFIG as int, ACPI_20_TABLE_GUID, t.acpi_rsdp)
    &&& t.smbios3 != 0 ==> entry(b, CONFIG + CONFIG_ENTRY, SMBIOS3_TABLE_GUID, t.smbios3)
    &&& t.smbios != 0 ==> entry(b, smbios, SMBIOS_TABLE_GUID, t.smbios)
}

/// The system table's bytes that hv writes: the header's signature, revision, and size, the
/// address of the vendor's name, and the configuration table's size and address.
pub open spec fn systab_field(i: int) -> bool {
    ||| 0 <= i < HDR_HEADERSIZE + 4
    ||| FW_VENDOR <= i < FW_VENDOR + 8
    ||| NR_TABLES <= i < SYSTAB_SIZE
}

/// `b`, at the physical address `base`, starts with hv's system table, whose configuration table
/// has `count` entries and which has no runtime services, boot services, or consoles, then the
/// vendor's name.
pub open spec fn header(b: Seq<u8>, base: u64, count: u64) -> bool {
    &&& CONFIG <= b.len()
    &&& le_u64(b, 0) == SIGNATURE
    &&& le_u32(b, HDR_REVISION as int) == REVISION
    &&& le_u32(b, HDR_HEADERSIZE as int) == SYSTAB_SIZE
    &&& le_u64(b, FW_VENDOR as int) == base + VENDOR
    &&& le_u64(b, NR_TABLES as int) == count
    &&& le_u64(b, TABLES as int) == base + CONFIG
    &&& forall|i: int| 0 <= i < SYSTAB_SIZE && !systab_field(i) ==> #[trigger] b[i] == 0
    &&& le_u64(b, VENDOR as int) == VENDOR_NAME
}

/// `b`, at the physical address `base`, starts with hv's system table, which lists `t` and has
/// no runtime services, boot services, or consoles, then the vendor's name and the configuration
/// table.
pub open spec fn systab(b: Seq<u8>, base: u64, t: Tables) -> bool {
    &&& CONFIG_END <= b.len()
    &&& header(b, base, count(t))
    &&& config(b, t)
}

} // verus!
