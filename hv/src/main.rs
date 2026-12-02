//! hv, the hypervisor image that hvloader jumps to after ExitBootServices.

#![no_std]
#![no_main]

mod entry;
mod gdt;

use core::arch::asm;
use core::fmt::{self, Write};
use core::panic::PanicInfo;
use core::{slice, str};

use hv_abi::boot::{BOOT_INFO_MAGIC, BOOT_INFO_VERSION, BootInfo};

use crate::gdt::CpuTables;

/// QEMU's `isa-debug-exit` port: writing `value` makes QEMU exit with `(value << 1) | 1`.
const DEBUG_EXIT_PORT: u16 = 0xf4;
const DEBUG_EXIT_SUCCESS: u32 = 0x10;
const DEBUG_EXIT_FAILURE: u32 = 0x11;

/// The bootstrap processor's descriptor tables and IST stacks.
static mut BSP_TABLES: CpuTables = CpuTables::new();

/// hv on the bootstrap processor, called by the entry stub with the BootInfo's address. It takes
/// over the processor from the firmware, prints a summary of the BootInfo on the serial console,
/// and then exits QEMU.
extern "C" fn main(boot_info: u64) -> ! {
    // SAFETY: hvloader passes the address of a BootInfo in identity-mapped memory.
    let info = unsafe { (boot_info as *const BootInfo).read() };
    // SAFETY: only the bootstrap processor uses its tables, and only through this call.
    unsafe { gdt::load(&raw mut BSP_TABLES) };
    if info.magic != BOOT_INFO_MAGIC || info.version != BOOT_INFO_VERSION {
        exit(DEBUG_EXIT_FAILURE);
    }
    let mut serial = Serial(info.console.serial_port);
    match summarize(&mut serial, &info) {
        Ok(()) => exit(DEBUG_EXIT_SUCCESS),
        Err(fmt::Error) => exit(DEBUG_EXIT_FAILURE),
    }
}

fn summarize(out: &mut impl Write, info: &BootInfo) -> fmt::Result {
    let map = &info.memory_map;
    let entries = map.size / u64::from(map.descriptor_size.max(1));
    writeln!(
        out,
        "hv: BootInfo v{}: {entries} memory map entries",
        info.version
    )?;
    let tables = &info.firmware;
    let (rsdp, smbios, smbios3) = (tables.acpi_rsdp, tables.smbios, tables.smbios3);
    writeln!(
        out,
        "hv: RSDP {rsdp:#x}, SMBIOS {smbios:#x}, SMBIOS3 {smbios3:#x}"
    )?;
    let fb = &info.framebuffer;
    let (width, height, stride) = (fb.width, fb.height, fb.stride);
    writeln!(
        out,
        "hv: GOP {width}x{height}, stride {stride}, format {}",
        fb.format.0
    )?;
    let ranges = [
        ("framebuffer", fb.memory),
        ("image", info.hv.image),
        ("pool", info.hv.pool),
        ("AP trampoline", info.hv.ap_trampoline),
        ("kernel", info.root.kernel),
        ("initrd", info.root.initrd),
    ];
    for (name, range) in ranges {
        writeln!(out, "hv: {name} at {:#x}, {} bytes", range.base, range.size)?;
    }
    let cmdline = info.root.cmdline;
    // A range without bytes is absent, and its base may be null, which `from_raw_parts` forbids.
    let bytes: &[u8] = if cmdline.size == 0 {
        &[]
    } else {
        // SAFETY: the command line is identity-mapped, and hvloader wrote `size` bytes there.
        unsafe { slice::from_raw_parts(cmdline.base as *const u8, cmdline.size as usize) }
    };
    writeln!(
        out,
        "hv: cmdline {:?}",
        str::from_utf8(bytes).unwrap_or("<not UTF-8>")
    )
}

/// A 16550 UART that the firmware already set up; port 0 discards the output.
struct Serial(u16);

impl Write for Serial {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        if self.0 == 0 {
            return Ok(());
        }
        for byte in text.bytes() {
            if byte == b'\n' {
                self.put(b'\r');
            }
            self.put(byte);
        }
        Ok(())
    }
}

impl Serial {
    fn put(&self, byte: u8) {
        const LINE_STATUS: u16 = 5;
        const TRANSMIT_EMPTY: u8 = 1 << 5;
        loop {
            let status: u8;
            // SAFETY: port I/O to the UART that BootInfo names touches no memory. The read clears
            // the line status error bits, which nothing else reads.
            unsafe {
                asm!("in al, dx", out("al") status, in("dx") self.0 + LINE_STATUS, options(nomem, nostack))
            };
            if status & TRANSMIT_EMPTY != 0 {
                break;
            }
        }
        // SAFETY: writing the transmit register only sends `byte`.
        unsafe { asm!("out dx, al", in("dx") self.0, in("al") byte, options(nomem, nostack)) };
    }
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
