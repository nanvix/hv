// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The boot parameters (the "zero page", `struct boot_params`) that the root kernel starts with:
//! its own setup header with the boot loader's fields filled in, the framebuffer, the address of
//! the root's RSDP, hv's EFI tables, and the e820 map (`zero-page.rst` and boot.rst in the kernel
//! tree).

use hv_abi_verus::boot::{Framebuffer, memory_descriptor};
use vstd::prelude::*;

use super::e820::{self, Region};
use super::efi::{self, Info};
use super::header::{SETUP_SECTS, SetupHeader};
use super::place::Span;
use super::screen;
use crate::bytes::{write_bytes, write_u8, write_u16, write_u32, write_u64};

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;
#[cfg(verus_only)]
use crate::bytes::spec::unchanged;

verus! {

/// The size of the boot parameters.
pub const SIZE: usize = 0x1000;

// The offsets of the fields that hv fills in, named as in `struct boot_params`,
// `struct efi_info`, and `struct setup_header`.
pub const ACPI_RSDP_ADDR: usize = 0x070;

pub const EXT_RAMDISK_IMAGE: usize = 0x0c0;

pub const EXT_RAMDISK_SIZE: usize = 0x0c4;

pub const EXT_CMD_LINE_PTR: usize = 0x0c8;

pub const EFI_LOADER_SIGNATURE: usize = 0x1c0;

pub const EFI_SYSTAB: usize = 0x1c4;

pub const EFI_MEMDESC_SIZE: usize = 0x1c8;

pub const EFI_MEMDESC_VERSION: usize = 0x1cc;

pub const EFI_MEMMAP: usize = 0x1d0;

pub const EFI_MEMMAP_SIZE: usize = 0x1d4;

pub const EFI_SYSTAB_HI: usize = 0x1d8;

pub const EFI_MEMMAP_HI: usize = 0x1dc;

pub const VID_MODE: usize = 0x1fa;

pub const TYPE_OF_LOADER: usize = 0x210;

pub const RAMDISK_IMAGE: usize = 0x218;

pub const RAMDISK_SIZE: usize = 0x21c;

pub const CMD_LINE_PTR: usize = 0x228;

pub const SETUP_DATA: usize = 0x250;

/// `efi_loader_signature`: a 64-bit EFI boot, "EL64".
pub const EL64: u32 = 0x3436_4c45;

/// `vid_mode`: "normal", the mode the firmware left.
pub const NORMAL_VGA: u16 = 0xffff;

/// `type_of_loader`: a boot loader without an assigned ID.
pub const UNDEFINED_LOADER: u8 = 0xff;

/// What the boot parameters point at, by physical address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pointers {
    /// The command line.
    pub cmdline: u64,
    /// The initrd; empty if there's none.
    pub initrd: Span,
    /// The first `setup_data` node, or 0 for none.
    pub setup_data: u64,
    /// The root's RSDP.
    pub acpi_rsdp: u64,
    /// hv's EFI system table and memory map.
    pub efi: Info,
}

/// Why hv can't build the boot parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The e820 map has fewer than two entries, which Linux takes for a missing map.
    Map,
}

/// Writes `efi_info` in the boot parameters `bp`: where the system table and memory map of `info`
/// are.
fn write_efi_info(bp: &mut [u8], info: Info)
    requires
        old(bp)@.len() >= SIZE,
    ensures
        spec::efi_info(final(bp)@, info),
        unchanged(old(bp)@, final(bp)@, EFI_LOADER_SIGNATURE as int, 0x20),
{
    write_u32(bp, EFI_LOADER_SIGNATURE, EL64);
    write_u32(bp, EFI_SYSTAB, info.systab as u32);
    write_u32(bp, EFI_MEMDESC_SIZE, efi::DESC_SIZE as u32);
    write_u32(bp, EFI_MEMDESC_VERSION, memory_descriptor::VERSION);
    write_u32(bp, EFI_MEMMAP, info.memmap as u32);
    write_u32(bp, EFI_MEMMAP_SIZE, info.memmap_size);
    write_u32(bp, EFI_SYSTAB_HI, (info.systab >> 32) as u32);
    write_u32(bp, EFI_MEMMAP_HI, (info.memmap >> 32) as u32);
}

/// Fills in the boot parameters at the start of `bp`, whose first [`SIZE`] bytes are zeros, for
/// the kernel `image` whose setup header is `header`: the header itself, the loader's fields and
/// `efi_info` from `ptrs`, the framebuffer `fb`, the RSDP's address, and the e820 map's first
/// entries. Leaves the other bytes alone, and on an error, `bp` is unchanged.
pub fn write(
    bp: &mut [u8],
    image: &[u8],
    header: &SetupHeader,
    ptrs: Pointers,
    map: &[Region],
    fb: &Framebuffer,
) -> (r: Result<(), Error>)
    requires
        old(bp)@.len() >= SIZE,
        forall|i: int| 0 <= i < SIZE ==> #[trigger] old(bp)@[i] == 0,
        header.wf(image@.len()),
        e820::spec::sorted(map@),
    ensures
        r is Ok <==> map@.len() >= 2,
        r is Ok ==> spec::valid(final(bp)@, image@, *header, ptrs, map@, *fb),
        r is Err ==> final(bp)@ == old(bp)@,
        unchanged(old(bp)@, final(bp)@, 0, SIZE as int),
{
    if map.len() < 2 {
        return Err(Error::Map);
    }
    let setup = vstd::slice::slice_subrange(image, SETUP_SECTS, header.header_end as usize);
    write_bytes(bp, SETUP_SECTS, setup);
    proof {
        assert forall|i: int| SETUP_SECTS <= i < header.header_end implies #[trigger] bp@[i]
            == image@[i] by {
            assert(bp@.subrange(SETUP_SECTS as int, header.header_end as int)[i - SETUP_SECTS]
                == setup@[i - SETUP_SECTS]);
        }
    }
    let ghost copied = bp@;
    write_u16(bp, VID_MODE, NORMAL_VGA);
    write_u8(bp, TYPE_OF_LOADER, UNDEFINED_LOADER);
    let (initrd, size) = if ptrs.initrd.start < ptrs.initrd.end {
        (ptrs.initrd.start, ptrs.initrd.end - ptrs.initrd.start)
    } else {
        (0, 0)
    };
    write_u32(bp, RAMDISK_IMAGE, initrd as u32);
    write_u32(bp, RAMDISK_SIZE, size as u32);
    write_u32(bp, CMD_LINE_PTR, ptrs.cmdline as u32);
    write_u64(bp, SETUP_DATA, ptrs.setup_data);
    write_u64(bp, ACPI_RSDP_ADDR, ptrs.acpi_rsdp);
    write_u32(bp, EXT_RAMDISK_IMAGE, (initrd >> 32) as u32);
    write_u32(bp, EXT_RAMDISK_SIZE, (size >> 32) as u32);
    write_u32(bp, EXT_CMD_LINE_PTR, (ptrs.cmdline >> 32) as u32);
    screen::write(bp, fb);
    write_efi_info(bp, ptrs.efi);
    e820::write_zeropage(bp, map);
    proof {
        assert forall|i: int|
            SETUP_SECTS <= i < header.header_end && !spec::loader_field(i) implies #[trigger] bp@[i]
            == image@[i] by {
            assert(copied[i] == image@[i]);
        }
    }
    Ok(())
}

} // verus!
