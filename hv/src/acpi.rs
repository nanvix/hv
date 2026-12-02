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

/// The most ACPI regions that hv tracks. Firmware reports a handful.
const MAX_REGIONS: usize = 64;

/// The memory map's ACPI regions that the entry identity map covers.
pub struct Memory {
    /// Each region's first and last-plus-one byte.
    regions: [(u64, u64); MAX_REGIONS],
    count: usize,
}

impl Memory {
    /// The ACPI regions of `boot`'s memory map.
    pub fn new(boot: &BootInfo) -> Self {
        let mut memory = Self {
            regions: [(0, 0); MAX_REGIONS],
            count: 0,
        };
        let map = &boot.memory_map;
        let stride = u64::from(map.descriptor_size);
        if stride < mem::size_of::<MemoryDescriptor>() as u64 {
            return memory;
        }
        for offset in (0..map.size / stride).map(|i| i * stride) {
            // SAFETY: the memory map is identity-mapped, and hvloader wrote `size` bytes of
            // descriptors there, `descriptor_size` bytes apart.
            let descriptor =
                unsafe { ((map.base + offset) as *const MemoryDescriptor).read_unaligned() };
            let acpi = [MemoryType::ACPI_RECLAIM, MemoryType::ACPI_NVS];
            let end = descriptor
                .number_of_pages
                .checked_mul(PAGE_SIZE)
                .and_then(|size| descriptor.physical_start.checked_add(size));
            if let Some(end) = end
                && acpi.contains(&descriptor.memory_type)
                && end <= boot.entry.identity_end
                && memory.count < MAX_REGIONS
            {
                memory.regions[memory.count] = (descriptor.physical_start, end);
                memory.count += 1;
            }
        }
        memory
    }
}

impl AcpiMemory for Memory {
    fn bytes_at(&self, address: u64) -> Option<&[u8]> {
        let &(_, end) = self.regions[..self.count]
            .iter()
            .find(|(start, end)| (*start..*end).contains(&address))?;
        // SAFETY: the entry identity map covers the region, firmware memory that nothing changes
        // after ExitBootServices, and the bytes end where the region does.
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
