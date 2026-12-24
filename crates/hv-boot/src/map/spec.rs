// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The memory map's meaning: its descriptors, when it's valid, and the memory that each
//! descriptor describes.

use vstd::prelude::*;

use hv_abi_verus::boot::{PAGE_SIZE, memory_descriptor, memory_type};

use super::{
    ATTRIBUTE, DESCRIPTOR_FIELDS, Descriptor, FirmwareKind, Kind, MEMORY_SP, NUMBER_OF_PAGES,
    PHYSICAL_START,
};
use crate::bytes::spec::{le_u32, le_u64};

verus! {

/// Whether `map` is a whole number of `size`-byte descriptors, each long enough for the fields
/// that hv reads, and 8-byte aligned, as UEFI lays them out.
pub open spec fn shaped(map: Seq<u8>, size: nat) -> bool {
    &&& size >= DESCRIPTOR_FIELDS
    &&& size % 8 == 0
    &&& map.len() % size == 0
}

/// The number of descriptors in `map`.
pub open spec fn count(map: Seq<u8>, size: nat) -> nat {
    map.len() / size
}

/// Descriptor `i` of `map`.
pub open spec fn descriptor(map: Seq<u8>, size: nat, i: int) -> Descriptor {
    Descriptor {
        memory_type: le_u32(map, i * size),
        physical_start: le_u64(map, i * size + PHYSICAL_START as int),
        pages: le_u64(map, i * size + NUMBER_OF_PAGES as int),
        attribute: le_u64(map, i * size + ATTRIBUTE as int),
    }
}

impl Descriptor {
    /// The first frame.
    pub open spec fn first(self) -> nat {
        self.physical_start as nat / PAGE_SIZE as nat
    }

    /// The frame after the last one.
    pub open spec fn end(self) -> nat {
        (self.first() + self.pages) as nat
    }

    /// The descriptor holds frame `frame`.
    pub open spec fn contains(self, frame: nat) -> bool {
        self.first() <= frame < self.end()
    }

    /// The descriptor is page-aligned and nonempty, and it ends at or below the frame `limit`.
    pub open spec fn fits(self, limit: nat) -> bool {
        &&& self.physical_start as nat % PAGE_SIZE as nat == 0
        &&& self.pages > 0
        &&& self.end() <= limit
    }

    /// The descriptors share no frame.
    pub open spec fn disjoint(self, other: Descriptor) -> bool {
        self.end() <= other.first() || other.end() <= self.first()
    }

    /// The kind of memory that the descriptor describes.
    pub open spec fn kind(self) -> Kind {
        kind(self.memory_type, self.attribute)
    }
}

/// Whether `map` is a valid memory map of `size`-byte descriptors in `version`'s layout: every
/// descriptor fits below the frame `limit`, and no two descriptors overlap.
pub open spec fn valid(map: Seq<u8>, size: nat, version: u32, limit: nat) -> bool {
    &&& version == memory_descriptor::VERSION
    &&& shaped(map, size)
    &&& forall|i: int| 0 <= i < count(map, size) ==> #[trigger] descriptor(map, size, i).fits(limit)
    &&& forall|i: int, j: int|
        #![trigger descriptor(map, size, i), descriptor(map, size, j)]
        0 <= i < j < count(map, size) ==> descriptor(map, size, i).disjoint(
            descriptor(map, size, j),
        )
}

/// The kind of memory that a descriptor of `memory_type` with the `attribute` bits describes:
/// Linux's EFI stub classes (`setup_e820`, with soft reservation on), with the memory types it
/// skips reserved, and unaccepted memory reserved too, since hv can't accept it. MMIO, which the
/// stub reserves, keeps a class of its own.
pub open spec fn kind(memory_type: u32, attribute: u64) -> Kind {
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

/// A range of `kind` holds memory: it isn't MMIO, reserved, or unusable.
pub open spec fn holds_memory(kind: Kind) -> bool {
    match kind {
        Kind::Firmware(kind) => !(kind is Reserved || kind is Mmio || kind is Unusable),
        _ => true,
    }
}

/// Memory of `kind` may become the root's RAM: it's RAM, or special-purpose memory, which Linux's
/// drivers can add to its RAM.
pub open spec fn may_be_ram(kind: Kind) -> bool {
    kind == Kind::Ram || kind == Kind::Firmware(FirmwareKind::SoftReserved)
}

} // verus!
