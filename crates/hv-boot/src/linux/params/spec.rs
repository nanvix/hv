// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the boot parameters that hv writes hold.

use hv_abi_verus::boot::{Framebuffer, memory_descriptor};
use vstd::prelude::*;

use super::{
    ACPI_RSDP_ADDR, CMD_LINE_PTR, EFI_LOADER_SIGNATURE, EFI_MEMDESC_SIZE, EFI_MEMDESC_VERSION,
    EFI_MEMMAP, EFI_MEMMAP_HI, EFI_MEMMAP_SIZE, EFI_SYSTAB, EFI_SYSTAB_HI, EL64, EXT_CMD_LINE_PTR,
    EXT_RAMDISK_IMAGE, EXT_RAMDISK_SIZE, NORMAL_VGA, Pointers, RAMDISK_IMAGE, RAMDISK_SIZE,
    SETUP_DATA, SIZE, TYPE_OF_LOADER, UNDEFINED_LOADER, VID_MODE,
};
use crate::bytes::spec::{le_u16, le_u32, le_u64};
use crate::linux::e820::spec::entry;
use crate::linux::e820::{ENTRY_SIZE, Region, ZEROPAGE_COUNT, ZEROPAGE_ENTRIES, ZEROPAGE_TABLE};
use crate::linux::efi::{self, Info};
use crate::linux::header::{SETUP_SECTS, SetupHeader};
use crate::linux::screen;

verus! {

/// The initrd's address and size in the boot parameters: both 0 if there's none.
pub open spec fn initrd(ptrs: Pointers) -> (u64, u64) {
    if ptrs.initrd.start < ptrs.initrd.end {
        (ptrs.initrd.start, (ptrs.initrd.end - ptrs.initrd.start) as u64)
    } else {
        (0, 0)
    }
}

/// How many of the map's entries the boot parameters hold.
pub open spec fn count(map: Seq<Region>) -> int {
    if map.len() < ZEROPAGE_ENTRIES {
        map.len() as int
    } else {
        ZEROPAGE_ENTRIES as int
    }
}

/// The setup header's bytes that hv fills in itself.
pub open spec fn loader_field(i: int) -> bool {
    ||| VID_MODE <= i < VID_MODE + 2
    ||| i == TYPE_OF_LOADER
    ||| RAMDISK_IMAGE <= i < RAMDISK_SIZE + 4
    ||| CMD_LINE_PTR <= i < CMD_LINE_PTR + 4
    ||| SETUP_DATA <= i < SETUP_DATA + 8
}

/// `bp`'s `efi_info` points at the system table and the memory map of `info`, their 64-bit
/// addresses split into their low and high halves, with descriptors of `efi_memory_desc_t`'s size
/// and version, for a 64-bit EFI boot.
pub open spec fn efi_info(bp: Seq<u8>, info: Info) -> bool {
    &&& le_u32(bp, EFI_LOADER_SIGNATURE as int) == EL64
    &&& le_u32(bp, EFI_SYSTAB as int) == info.systab as u32
    &&& le_u32(bp, EFI_SYSTAB_HI as int) == (info.systab >> 32) as u32
    &&& le_u32(bp, EFI_MEMDESC_SIZE as int) == efi::DESC_SIZE
    &&& le_u32(bp, EFI_MEMDESC_VERSION as int) == memory_descriptor::VERSION
    &&& le_u32(bp, EFI_MEMMAP as int) == info.memmap as u32
    &&& le_u32(bp, EFI_MEMMAP_HI as int) == (info.memmap >> 32) as u32
    &&& le_u32(bp, EFI_MEMMAP_SIZE as int) == info.memmap_size
}

/// The bytes that hv writes: `screen_info`, the setup header, the RSDP's address, the high halves
/// of the loader's pointers, `efi_info`, and the e820 map's first `count` entries and their
/// number.
pub open spec fn written(i: int, header_end: int, count: int) -> bool {
    ||| 0 <= i < screen::SIZE
    ||| SETUP_SECTS <= i < header_end
    ||| ACPI_RSDP_ADDR <= i < ACPI_RSDP_ADDR + 8
    ||| EXT_RAMDISK_IMAGE <= i < EXT_CMD_LINE_PTR + 4
    ||| EFI_LOADER_SIGNATURE <= i < EFI_MEMMAP_HI + 4
    ||| i == ZEROPAGE_COUNT
    ||| ZEROPAGE_TABLE <= i < ZEROPAGE_TABLE + count * ENTRY_SIZE
}

/// `bp` holds the boot parameters for the kernel `image` with the setup header `header`: the
/// image's own header bytes except for the loader's fields, which point at `ptrs` (the 64-bit
/// pointers split into their low and high halves), the `screen_info` of `fb`, the RSDP's address,
/// `efi_info`, the first entries of `map`, and zeros everywhere else.
pub open spec fn valid(
    bp: Seq<u8>,
    image: Seq<u8>,
    header: SetupHeader,
    ptrs: Pointers,
    map: Seq<Region>,
    fb: Framebuffer,
) -> bool {
    let (initrd, size) = initrd(ptrs);
    &&& bp.len() == SIZE
    &&& screen::spec::valid(bp, fb)
    &&& efi_info(bp, ptrs.efi)
    &&& forall|i: int|
        SETUP_SECTS <= i < header.header_end && !loader_field(i) ==> #[trigger] bp[i] == image[i]
    &&& le_u16(bp, VID_MODE as int) == NORMAL_VGA
    &&& bp[TYPE_OF_LOADER as int] == UNDEFINED_LOADER
    &&& le_u32(bp, RAMDISK_IMAGE as int) == initrd as u32
    &&& le_u32(bp, EXT_RAMDISK_IMAGE as int) == (initrd >> 32) as u32
    &&& le_u32(bp, RAMDISK_SIZE as int) == size as u32
    &&& le_u32(bp, EXT_RAMDISK_SIZE as int) == (size >> 32) as u32
    &&& le_u32(bp, CMD_LINE_PTR as int) == ptrs.cmdline as u32
    &&& le_u32(bp, EXT_CMD_LINE_PTR as int) == (ptrs.cmdline >> 32) as u32
    &&& le_u64(bp, SETUP_DATA as int) == ptrs.setup_data
    &&& le_u64(bp, ACPI_RSDP_ADDR as int) == ptrs.acpi_rsdp
    &&& bp[ZEROPAGE_COUNT as int] == count(map)
    &&& forall|j: int|
        0 <= j < count(map) ==> #[trigger] entry(bp, ZEROPAGE_TABLE + j * ENTRY_SIZE, map[j])
    &&& forall|i: int|
        0 <= i < SIZE && !written(i, header.header_end as int, count(map)) ==> #[trigger] bp[i] == 0
}

} // verus!
