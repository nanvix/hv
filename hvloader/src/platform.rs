//! Platform information for hv: firmware tables, the framebuffer, and the extent of memory.

use hv_abi::boot::{FirmwareTables, Framebuffer, PAGE_SIZE, PhysRange, PixelFormat};
use uefi::boot::{self, MemoryType, OpenProtocolAttributes, OpenProtocolParams};
use uefi::mem::memory_map::MemoryMap as _;
use uefi::proto::console::gop::{self, GraphicsOutput};
use uefi::system;
use uefi::table::cfg::ConfigTableEntry;

use crate::error::{Context, Result};

/// The ACPI and SMBIOS entry points in the UEFI configuration table.
pub fn firmware_tables() -> FirmwareTables {
    system::with_config_table(|entries| {
        let find = |guid| {
            let entry = entries.iter().find(|entry| entry.guid == guid);
            entry.map_or(0, |entry| entry.address as u64)
        };
        FirmwareTables {
            acpi_rsdp: find(ConfigTableEntry::ACPI2_GUID),
            smbios: find(ConfigTableEntry::SMBIOS_GUID),
            smbios3: find(ConfigTableEntry::SMBIOS3_GUID),
        }
    })
}

/// The first GOP's framebuffer, in its current mode; absent without a GOP or in a blt-only mode.
pub fn framebuffer() -> Framebuffer {
    let Ok(handle) = boot::get_handle_for_protocol::<GraphicsOutput>() else {
        return Framebuffer::default();
    };
    let params = OpenProtocolParams {
        handle,
        agent: boot::image_handle(),
        controller: None,
    };
    // SAFETY: unlike an exclusive open, `GetProtocol` leaves the GOP to the console drivers that
    // use it; hvloader only reads the current mode, and the GOP stays installed meanwhile.
    let gop = unsafe {
        boot::open_protocol::<GraphicsOutput>(params, OpenProtocolAttributes::GetProtocol)
    };
    let Ok(mut gop) = gop else {
        return Framebuffer::default();
    };
    let mode = gop.current_mode_info();
    let format = match mode.pixel_format() {
        gop::PixelFormat::Rgb => PixelFormat::RGB,
        gop::PixelFormat::Bgr => PixelFormat::BGR,
        gop::PixelFormat::Bitmask => PixelFormat::BITMASK,
        gop::PixelFormat::BltOnly => return Framebuffer::default(),
    };
    let masks = mode.pixel_bitmask().unwrap_or_default();
    let (width, height) = mode.resolution();
    let mut memory = gop.frame_buffer();
    Framebuffer {
        memory: PhysRange {
            base: memory.as_mut_ptr() as u64,
            size: memory.size() as u64,
        },
        width: width as u32,
        height: height as u32,
        stride: mode.stride() as u32,
        format,
        red_mask: masks.red,
        green_mask: masks.green,
        blue_mask: masks.blue,
        reserved_mask: masks.reserved,
    }
}

/// The end of the highest range in the firmware's memory map.
pub fn memory_end() -> Result<u64> {
    let map = boot::memory_map(MemoryType::LOADER_DATA).context("reading the memory map")?;
    let ends = map
        .entries()
        .map(|range| range.phys_start + range.page_count * PAGE_SIZE);
    Ok(ends.max().unwrap_or(0))
}
