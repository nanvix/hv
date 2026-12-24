// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The firmware's UEFI memory map, as BootInfo carries it: checking its descriptors, and the kind
//! of memory that each one describes.

use core::mem::offset_of;

use vstd::prelude::*;

use hv_abi_verus::boot::{MemoryDescriptor, memory_descriptor, memory_type};

use crate::bytes;
#[cfg(verus_only)]
use spec::{count, shaped, valid};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The length of the descriptor fields that hv reads, `size_of::<MemoryDescriptor>()`. The
/// firmware's descriptors may be longer.
pub const DESCRIPTOR_FIELDS: usize = 40;

/// The offset of a descriptor's `physical_start`.
pub const PHYSICAL_START: usize = 8;

/// The offset of a descriptor's `number_of_pages`.
pub const NUMBER_OF_PAGES: usize = 24;

/// The offset of a descriptor's `attribute`.
pub const ATTRIBUTE: usize = 32;

/// `EFI_MEMORY_SP`: the memory is for specific uses, such as high-bandwidth memory, and the
/// operating system shouldn't treat it as general-purpose RAM.
pub const MEMORY_SP: u64 = 0x4_0000;

/// Memory that the firmware keeps, in the classes that Linux's e820 map tells apart.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FirmwareKind {
    Reserved,
    /// MMIO that the firmware lists (`EfiMemoryMappedIO` and `EfiMemoryMappedIOPortSpace`), which
    /// Linux's e820 map reserves, but which the root's EPT must tell from memory.
    Mmio,
    AcpiReclaim,
    AcpiNvs,
    Unusable,
    Persistent,
    /// Special-purpose memory (`EFI_MEMORY_SP`), which Linux keeps out of its RAM for the drivers
    /// that claim it (e820's soft-reserved type).
    SoftReserved,
}

/// What a range of frames holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// RAM for the root.
    Ram,
    /// hv's own memory.
    Hv,
    /// Memory that the firmware keeps.
    Firmware(FirmwareKind),
}

/// The fields of a descriptor that hv uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Descriptor {
    /// The UEFI memory type.
    pub memory_type: u32,
    /// The first byte, page-aligned in a valid map.
    pub physical_start: u64,
    /// The size, in pages.
    pub pages: u64,
    /// The `EFI_MEMORY_*` capability and attribute bits.
    pub attribute: u64,
}

/// Why a memory map is unusable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The descriptors' version or size isn't one that hv reads, or the map isn't a whole number
    /// of descriptors.
    Format,
    /// Descriptor `index` isn't page-aligned, is empty, or ends above the frame limit.
    Descriptor(usize),
    /// Descriptors `first` and `second` overlap.
    Overlap(usize, usize),
}

/// Checks the memory map `map`, of `descriptor_size`-byte descriptors in `descriptor_version`'s
/// layout: every descriptor is page-aligned, nonempty, and ends at or below the frame `limit`,
/// and no two descriptors overlap. The firmware needn't sort them: OVMF lists the MMIO below 4 GiB
/// after the RAM above it. Returns the number of descriptors.
pub fn check(map: &[u8], descriptor_size: u32, descriptor_version: u32, limit: u64) -> (result:
    Result<usize, Error>)
    ensures
        match result {
            Ok(n) => valid(map@, descriptor_size as nat, descriptor_version, limit as nat) && n
                == count(map@, descriptor_size as nat),
            Err(_) => !valid(map@, descriptor_size as nat, descriptor_version, limit as nat),
        },
{
    let size = descriptor_size as usize;
    if descriptor_version != memory_descriptor::VERSION || size < DESCRIPTOR_FIELDS
        || !size.is_multiple_of(8) || !map.len().is_multiple_of(size) {
        return Err(Error::Format);
    }
    let n = map.len() / size;
    let mut i: usize = 0;
    while i < n
        invariant
            shaped(map@, size as nat),
            descriptor_version == memory_descriptor::VERSION,
            size == descriptor_size,
            n == count(map@, size as nat),
            i <= n,
            forall|j: int|
                0 <= j < i ==> #[trigger] spec::descriptor(map@, size as nat, j).fits(limit as nat),
            forall|j: int, k: int|
                #![trigger spec::descriptor(map@, size as nat, j), spec::descriptor(map@, size as nat, k)]
                0 <= j < k < i ==> spec::descriptor(map@, size as nat, j).disjoint(
                    spec::descriptor(map@, size as nat, k),
                ),
        decreases n - i,
    {
        let d = descriptor(map, descriptor_size, i);
        let first = d.physical_start / hv_abi_verus::boot::PAGE_SIZE;
        if !d.physical_start.is_multiple_of(hv_abi_verus::boot::PAGE_SIZE) || d.pages == 0 || first
            > limit || d.pages > limit - first {
            proof {
                assert(!spec::descriptor(map@, size as nat, i as int).fits(limit as nat));
            }
            return Err(Error::Descriptor(i));
        }
        let end = first + d.pages;
        let mut j: usize = 0;
        while j < i
            invariant
                shaped(map@, size as nat),
                size == descriptor_size,
                n == count(map@, size as nat),
                i < n,
                j <= i,
                d == spec::descriptor(map@, size as nat, i as int),
                first == d.first(),
                end == d.end(),
                forall|k: int|
                    0 <= k < i ==> #[trigger] spec::descriptor(map@, size as nat, k).fits(
                        limit as nat,
                    ),
                forall|k: int|
                    0 <= k < j ==> (#[trigger] spec::descriptor(map@, size as nat, k)).disjoint(d),
            decreases i - j,
        {
            let other = descriptor(map, descriptor_size, j);
            let other_first = other.physical_start / hv_abi_verus::boot::PAGE_SIZE;
            proof {
                assert(other.fits(limit as nat));
            }
            if other_first < end && first < other_first + other.pages {
                proof {
                    assert(!spec::descriptor(map@, size as nat, j as int).disjoint(d));
                }
                return Err(Error::Overlap(j, i));
            }
            j += 1;
        }
        i += 1;
    }
    Ok(n)
}

/// Descriptor `index` of the map `map`, whose descriptors are `descriptor_size` bytes long.
pub fn descriptor(map: &[u8], descriptor_size: u32, index: usize) -> (d: Descriptor)
    requires
        shaped(map@, descriptor_size as nat),
        index < count(map@, descriptor_size as nat),
    ensures
        d == spec::descriptor(map@, descriptor_size as nat, index as int),
{
    proof {
        proofs::lemma_descriptor_in_map(map.len() as nat, descriptor_size as nat, index as nat);
    }
    let offset = index * descriptor_size as usize;
    Descriptor {
        memory_type: bytes::read_u32(map, offset),
        physical_start: bytes::read_u64(map, offset + PHYSICAL_START),
        pages: bytes::read_u64(map, offset + NUMBER_OF_PAGES),
        attribute: bytes::read_u64(map, offset + ATTRIBUTE),
    }
}

/// The kind of memory that a descriptor of `memory_type` with the `attribute` bits describes,
/// as Linux's EFI stub classifies it for its e820 map (`setup_e820`, with soft reservation on),
/// except that memory types it doesn't know are reserved, and so is unaccepted memory: the stub
/// accepts it and makes it RAM, but hv can't accept memory, and UEFI requires that before use.
/// MMIO keeps a class of its own, which the e820 map reserves as the stub does.
pub fn kind(memory_type: u32, attribute: u64) -> (k: Kind)
    ensures
        k == spec::kind(memory_type, attribute),
{
    if memory_type == memory_type::CONVENTIONAL.0 && attribute & MEMORY_SP != 0 {
        Kind::Firmware(FirmwareKind::SoftReserved)
    } else if memory_type == memory_type::LOADER_CODE.0 || memory_type == memory_type::LOADER_DATA.0
        || memory_type == memory_type::BOOT_SERVICES_CODE.0 || memory_type
        == memory_type::BOOT_SERVICES_DATA.0 || memory_type == memory_type::CONVENTIONAL.0 {
        Kind::Ram
    } else if memory_type == memory_type::ACPI_RECLAIM.0 {
        Kind::Firmware(FirmwareKind::AcpiReclaim)
    } else if memory_type == memory_type::ACPI_NVS.0 {
        Kind::Firmware(FirmwareKind::AcpiNvs)
    } else if memory_type == memory_type::UNUSABLE.0 {
        Kind::Firmware(FirmwareKind::Unusable)
    } else if memory_type == memory_type::PERSISTENT.0 {
        Kind::Firmware(FirmwareKind::Persistent)
    } else if memory_type == memory_type::MMIO.0 || memory_type == memory_type::MMIO_PORT_SPACE.0 {
        Kind::Firmware(FirmwareKind::Mmio)
    } else {
        Kind::Firmware(FirmwareKind::Reserved)
    }
}

/// Whether a range of `kind` holds memory, whoever keeps it. The others are MMIO, ranges that the
/// firmware reserves, which may be a device's registers, and memory that it calls unusable.
/// [`kind`] makes the memory of the firmware's runtime services reserved, and unaccepted memory
/// too, so they count as none.
pub fn holds_memory(kind: Kind) -> (r: bool)
    ensures
        r == spec::holds_memory(kind),
{
    !matches!(
        kind,
        Kind::Firmware(FirmwareKind::Reserved | FirmwareKind::Mmio | FirmwareKind::Unusable)
    )
}

/// Whether memory of `kind` may become the root's RAM: it's RAM, or special-purpose memory,
/// which Linux's drivers can add to its RAM. hv keeps such memory out of its framebuffer and in
/// its entry identity map, as it does RAM.
pub fn may_be_ram(kind: Kind) -> (r: bool)
    ensures
        r == spec::may_be_ram(kind),
{
    matches!(kind, Kind::Ram | Kind::Firmware(FirmwareKind::SoftReserved))
}

} // verus!

const _: () = {
    assert!(size_of::<MemoryDescriptor>() == DESCRIPTOR_FIELDS);
    assert!(offset_of!(MemoryDescriptor, memory_type) == 0);
    assert!(offset_of!(MemoryDescriptor, physical_start) == PHYSICAL_START);
    assert!(offset_of!(MemoryDescriptor, number_of_pages) == NUMBER_OF_PAGES);
    assert!(offset_of!(MemoryDescriptor, attribute) == ATTRIBUTE);
};
