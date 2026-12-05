// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The firmware's ACPI tables, at boot. hv reads them only from the memory map's ACPI regions
//! (ACPI reclaim and NVS memory), on the entry identity map, through which `hv_acpi`'s verified
//! lookup (`lookup::tables`) and parsers find and decode them.

use core::{mem, slice};

use hv_abi::boot::{BootInfo, MemoryDescriptor, MemoryType, PAGE_SIZE};
use hv_acpi::root_view::AcpiMemory;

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
