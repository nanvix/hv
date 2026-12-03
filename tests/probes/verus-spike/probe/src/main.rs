// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Verus toolchain spike: runs the verified bitmap allocator on bare metal under QEMU (throwaway).
//!
//! The same code builds as a UEFI application (`x86_64-unknown-uefi`) and as an ELF that QEMU boots
//! directly (`x86_64-unknown-none`). Either one prints its result to COM1 and exits QEMU through
//! `isa-debug-exit`.

#![no_std]
#![no_main]

extern crate alloc;

mod demo;
mod heap;
#[cfg(target_os = "none")]
mod pvh;
mod serial;
#[cfg(target_os = "uefi")]
mod uefi;

use core::fmt::Write;
use core::panic::PanicInfo;

fn main() -> ! {
    let passed = demo::run(&mut serial::Com1);
    serial::exit_qemu(passed)
}

#[panic_handler]
fn panic(info: &PanicInfo) -> ! {
    let _ = writeln!(serial::Com1, "verus-spike-probe: {info}");
    serial::exit_qemu(false)
}
