// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The firmware's ACPI tables, at boot. hv reads them only from the memory map's ACPI regions
//! (ACPI reclaim and NVS memory), on the entry identity map, and hands their bytes to `hv_acpi`'s
//! verified lookup and parsers.

use core::{mem, slice};

use hv_abi::boot::{BootInfo, MemoryDescriptor, MemoryType, PAGE_SIZE};
use hv_acpi::Error;
use hv_acpi::dmar;
use hv_acpi::fadt::{self, Fadt};
use hv_acpi::hpet::{self, Hpet};
use hv_acpi::madt::{self, Madt};
use hv_acpi::root_view::{self, AcpiMemory};
use hv_acpi::rsdp::Rsdp;

/// The memory types of the memory map's ACPI regions.
const ACPI: [MemoryType; 2] = [MemoryType::ACPI_RECLAIM, MemoryType::ACPI_NVS];

/// The memory map's ACPI regions that the entry identity map covers. Each lookup searches the
/// whole memory map, so every such region counts, however many the firmware reports and in
/// whatever order.
pub struct Memory {
    /// The memory map's address and size, in bytes.
    base: u64,
    size: u64,
    /// The distance between the memory map's descriptors, in bytes.
    stride: u64,
    /// The end of the entry identity map.
    identity_end: u64,
}

impl Memory {
    /// The ACPI regions of `boot`'s memory map.
    pub fn new(boot: &BootInfo) -> Self {
        let map = &boot.memory_map;
        Self {
            base: map.base,
            size: map.size,
            stride: u64::from(map.descriptor_size),
            identity_end: boot.entry.identity_end,
        }
    }

    /// Each ACPI region's first and last-plus-one byte.
    fn regions(&self) -> impl Iterator<Item = (u64, u64)> + '_ {
        let count = if self.stride < mem::size_of::<MemoryDescriptor>() as u64 {
            0
        } else {
            self.size / self.stride
        };
        (0..count).filter_map(move |index| {
            // SAFETY: the memory map is identity-mapped, and hvloader wrote `size` bytes of
            // descriptors there, `stride` bytes apart. Each read stays within them: `stride` is at
            // least a descriptor's size, and `index < size / stride`.
            let descriptor = unsafe {
                ((self.base + index * self.stride) as *const MemoryDescriptor).read_unaligned()
            };
            let end = descriptor
                .number_of_pages
                .checked_mul(PAGE_SIZE)
                .and_then(|size| descriptor.physical_start.checked_add(size))?;
            (ACPI.contains(&descriptor.memory_type) && end <= self.identity_end)
                .then_some((descriptor.physical_start, end))
        })
    }
}

impl AcpiMemory for Memory {
    fn bytes_at(&self, address: u64) -> Option<&[u8]> {
        // No slice starts at the null pointer, even where an ACPI region holds physical page 0.
        if address == 0 {
            return None;
        }
        let (_, end) = self
            .regions()
            .find(|(start, end)| (*start..*end).contains(&address))?;
        // SAFETY: the entry identity map covers the region, firmware memory that nothing changes
        // after ExitBootServices, and the bytes end where the region does. `address` isn't null.
        Some(unsafe { slice::from_raw_parts(address as *const u8, (end - address) as usize) })
    }
}

/// The tables that hv uses.
pub struct Tables<'a> {
    /// The processors and the interrupt controllers.
    pub madt: Madt<'a>,
    /// The fixed ACPI hardware, among it the PM timer, if the firmware lists the table.
    pub fadt: Option<Fadt>,
    /// The HPET, if the firmware lists one.
    pub hpet: Option<Hpet>,
    /// The DMAR, which VT-d parses, if the firmware lists one.
    pub dmar: Option<&'a [u8]>,
}

/// Finds the tables that hv uses through the RSDP at `rsdp`, and parses them.
pub fn tables(memory: &Memory, rsdp: u64) -> Result<Tables<'_>, Error> {
    let rsdp = Rsdp::parse(memory.bytes_at(rsdp).ok_or(Error::Address)?)?;
    let find = |signature| optional(root_view::find(memory, &rsdp, signature));
    let madt = Madt::parse(find(&madt::SIGNATURE)?.ok_or(Error::Missing)?)?;
    let fadt = find(&fadt::SIGNATURE)?.map(Fadt::parse).transpose()?;
    let hpet = find(&hpet::SIGNATURE)?.map(Hpet::parse).transpose()?;
    let dmar = find(&dmar::SIGNATURE)?;
    Ok(Tables {
        madt,
        fadt,
        hpet,
        dmar,
    })
}

/// A table that the firmware may leave out: `None` if it does.
fn optional(table: Result<&[u8], Error>) -> Result<Option<&[u8]>, Error> {
    match table {
        Ok(table) => Ok(Some(table)),
        Err(Error::Missing) => Ok(None),
        Err(error) => Err(error),
    }
}
