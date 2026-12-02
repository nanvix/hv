// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The UEFI entry point. The probe needs no boot services: it allocates from its own arena and
//! prints through the serial port.

use core::ffi::c_void;

#[unsafe(export_name = "efi_main")]
extern "efiapi" fn efi_main(_image: *mut c_void, _system_table: *mut c_void) -> usize {
    crate::main()
}
