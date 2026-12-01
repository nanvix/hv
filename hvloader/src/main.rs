//! hvloader, the UEFI application that loads hv and the root partition's kernel.

#![no_std]
#![no_main]

use core::ffi::c_void;
use core::panic::PanicInfo;

const EFI_SUCCESS: usize = 0;

/// UEFI image entry point. A stub until `uefi-loader` implements the loader.
#[unsafe(export_name = "efi_main")]
pub extern "efiapi" fn efi_main(_image: *mut c_void, _system_table: *mut c_void) -> usize {
    EFI_SUCCESS
}

#[panic_handler]
fn panic(_info: &PanicInfo) -> ! {
    loop {
        core::hint::spin_loop();
    }
}
