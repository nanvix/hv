//! hvloader, the UEFI application that loads hv and the root partition's kernel.

#![no_std]
#![no_main]

use core::arch::asm;
use core::ffi::c_void;
use core::panic::PanicInfo;

const COM1: u16 = 0x3f8;
/// QEMU's isa-debug-exit port, and the value that the `boot-smoke` scenario expects.
const DEBUG_EXIT: (u16, u32) = (0xf4, 0x10);

/// UEFI image entry point. A stub until `uefi-loader` implements the loader: under QEMU it prints a
/// marker on COM1 and ends the `boot-smoke` scenario.
#[unsafe(export_name = "efi_main")]
pub extern "efiapi" fn efi_main(_image: *mut c_void, _system_table: *mut c_void) -> usize {
    for &byte in b"hvloader: started\r\n" {
        // SAFETY: the write goes to COM1's transmit register, which firmware has set up; it touches
        // no memory. QEMU's UART takes every byte, so the stub doesn't poll the line status.
        unsafe { asm!("out dx, al", in("dx") COM1, in("al") byte, options(nomem, nostack)) };
    }
    let (port, value) = DEBUG_EXIT;
    // SAFETY: under QEMU, the write asks isa-debug-exit to end the VM; it touches no memory.
    unsafe { asm!("out dx, eax", in("dx") port, in("eax") value, options(nomem, nostack)) };
    // QEMU ends the VM asynchronously, so keep the firmware from running on in the meantime.
    loop {
        // SAFETY: `hlt` only pauses the CPU until the next interrupt; it touches no memory.
        unsafe { asm!("hlt", options(nomem, nostack)) };
    }
}

#[panic_handler]
fn panic(_info: &PanicInfo) -> ! {
    loop {
        core::hint::spin_loop();
    }
}
