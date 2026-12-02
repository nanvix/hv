//! hv, the hypervisor image that hvloader jumps to after ExitBootServices.

#![no_std]
#![no_main]

mod entry;
mod gdt;
mod log;

use core::arch::asm;
use core::panic::PanicInfo;
use core::{slice, str};

use hv_abi::boot::{BOOT_INFO_MAGIC, BOOT_INFO_VERSION, BootInfo};

use crate::gdt::CpuTables;
use crate::log::info;

/// QEMU's `isa-debug-exit` port: writing `value` makes QEMU exit with `(value << 1) | 1`.
const DEBUG_EXIT_PORT: u16 = 0xf4;
const DEBUG_EXIT_SUCCESS: u32 = 0x10;
const DEBUG_EXIT_FAILURE: u32 = 0x11;

/// The bootstrap processor's descriptor tables and IST stacks.
static mut BSP_TABLES: CpuTables = CpuTables::new();

/// hv on the bootstrap processor, called by the entry stub with the BootInfo's address. It takes
/// over the processor from the firmware, starts the log, logs a summary of the BootInfo, and then
/// exits QEMU.
extern "C" fn main(boot_info: u64) -> ! {
    // SAFETY: hvloader passes the address of a BootInfo in identity-mapped memory.
    let boot = unsafe { (boot_info as *const BootInfo).read() };
    // SAFETY: only the bootstrap processor uses its tables, and only through this call.
    unsafe { gdt::load(&raw mut BSP_TABLES) };
    if boot.magic != BOOT_INFO_MAGIC || boot.version != BOOT_INFO_VERSION {
        exit(DEBUG_EXIT_FAILURE);
    }
    log::init(&boot.console);
    info!("version {}", env!("CARGO_PKG_VERSION"));
    summarize(&boot);
    exit(DEBUG_EXIT_SUCCESS)
}

/// Logs what `boot` describes.
fn summarize(boot: &BootInfo) {
    let map = &boot.memory_map;
    let entries = map.size / u64::from(map.descriptor_size.max(1));
    info!("BootInfo v{}: {entries} memory map entries", boot.version);
    let tables = &boot.firmware;
    info!(
        "RSDP {:#x}, SMBIOS {:#x}, SMBIOS3 {:#x}",
        tables.acpi_rsdp, tables.smbios, tables.smbios3
    );
    let fb = &boot.framebuffer;
    info!(
        "GOP {}x{}, stride {}, format {}",
        fb.width, fb.height, fb.stride, fb.format.0
    );
    let ranges = [
        ("framebuffer", fb.memory),
        ("image", boot.hv.image),
        ("pool", boot.hv.pool),
        ("AP trampoline", boot.hv.ap_trampoline),
        ("kernel", boot.root.kernel),
        ("initrd", boot.root.initrd),
    ];
    for (name, range) in ranges {
        info!("{name} at {:#x}, {} bytes", range.base, range.size);
    }
    let cmdline = boot.root.cmdline;
    // A range without bytes is absent, and its base may be null, which `from_raw_parts` forbids.
    let bytes: &[u8] = if cmdline.size == 0 {
        &[]
    } else {
        // SAFETY: the command line is identity-mapped, and hvloader wrote `size` bytes there.
        unsafe { slice::from_raw_parts(cmdline.base as *const u8, cmdline.size as usize) }
    };
    info!(
        "cmdline {:?}",
        str::from_utf8(bytes).unwrap_or("<not UTF-8>")
    );
}

fn exit(value: u32) -> ! {
    // SAFETY: under QEMU this ends the VM; elsewhere the port is unused, and hv halts.
    unsafe {
        asm!("out dx, eax", in("dx") DEBUG_EXIT_PORT, in("eax") value, options(nomem, nostack))
    };
    halt()
}

#[panic_handler]
fn panic(_info: &PanicInfo) -> ! {
    exit(DEBUG_EXIT_FAILURE)
}

fn halt() -> ! {
    loop {
        // SAFETY: `hlt` only pauses the CPU until the next interrupt; it touches no memory.
        unsafe { asm!("hlt", options(nomem, nostack)) };
    }
}
