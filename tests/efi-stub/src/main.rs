// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stand-in for a Linux kernel's EFI stub, for hvloader's native mode (the `native` scenario).
//! Like the stub, it reads its command line from its load options, and its initramfs through the
//! LoadFile2 protocol on the vendor media device path of Linux's `LINUX_EFI_INITRD_MEDIA_GUID`. It
//! prints both on the console, then ends the run through isa-debug-exit. With `efi-stub.hang=<seq>`
//! on a boot whose directory `hv.bm.seq=<seq>` names, it hangs instead, so that only the platform's
//! watchdog ends that boot (the `watchdog-reset` scenario).

#![no_std]
#![no_main]

extern crate alloc;

use alloc::string::String;
use alloc::vec::Vec;
use core::arch::asm;

use uefi::proto::device_path::DevicePath;
use uefi::proto::device_path::build::{self, DevicePathBuilder};
use uefi::proto::loaded_image::LoadedImage;
use uefi::proto::media::load_file::LoadFile2;
use uefi::{Guid, Status, boot, entry, guid, println};

/// The vendor of the device path on which Linux's stub looks for its initramfs.
const INITRD_MEDIA: Guid = guid!("5568e427-68fc-4f3d-ac74-ca555231cc68");

/// isa-debug-exit's port.
const DEBUG_EXIT: u16 = 0xf4;

/// What the scenario passes on: QEMU then exits with 0x21.
const PASSED: u8 = 0x10;

#[entry]
fn main() -> Status {
    let cmdline = match report() {
        Ok(cmdline) => cmdline,
        Err(error) => {
            println!("efi-stub: {}", error.status());
            return Status::LOAD_ERROR;
        }
    };
    if hangs(&cmdline) {
        println!("efi-stub: hanging, so that only the platform's watchdog ends this boot");
    } else {
        // SAFETY: isa-debug-exit only ends QEMU, which the scenario attaches at this port.
        unsafe {
            asm!("out dx, al", in("dx") DEBUG_EXIT, in("al") PASSED, options(nomem, nostack))
        };
    }
    loop {
        // SAFETY: halting waits for QEMU to end the run, or for the watchdog to reset the machine.
        unsafe { asm!("hlt", options(nomem, nostack)) };
    }
}

/// Whether `cmdline` asks the stub to hang on this boot: `efi-stub.hang=<seq>`, where
/// `hv.bm.seq=<seq>` names this boot's directory.
fn hangs(cmdline: &str) -> bool {
    let words = || cmdline.split_ascii_whitespace();
    let this = words().find_map(|word| word.strip_prefix("hv.bm.seq="));
    this.is_some() && words().any(|word| word.strip_prefix("efi-stub.hang=") == this)
}

/// Prints the command line and the initramfs, and returns the command line.
fn report() -> uefi::Result<String> {
    let image = boot::open_protocol_exclusive::<LoadedImage>(boot::image_handle())?;
    let cmdline = image
        .load_options_as_cstr16()
        .map_err(|_| Status::INVALID_PARAMETER)?;
    println!("efi-stub: command line \"{cmdline}\"");
    let cmdline = String::from(cmdline);
    drop(image);
    let mut buffer = Vec::new();
    let vendor = build::media::Vendor {
        vendor_guid: INITRD_MEDIA,
        vendor_defined_data: &[],
    };
    let path = DevicePathBuilder::with_vec(&mut buffer)
        .push(&vendor)
        .and_then(|builder| builder.finalize())
        .map_err(|_| Status::OUT_OF_RESOURCES)?;
    let mut rest: &DevicePath = path;
    let handle = boot::locate_device_path::<LoadFile2>(&mut rest)?;
    let initrd = boot::open_protocol_exclusive::<LoadFile2>(handle)?.load_file(rest)?;
    let text: Vec<u8> = initrd.iter().map(|&byte| printable(byte)).collect();
    let text = core::str::from_utf8(&text).unwrap_or_default();
    println!("efi-stub: initramfs of {} bytes: \"{text}\"", initrd.len());
    Ok(cmdline)
}

/// `byte`, or `?` if it isn't printable ASCII.
fn printable(byte: u8) -> u8 {
    if byte.is_ascii_graphic() || byte == b' ' {
        byte
    } else {
        b'?'
    }
}
