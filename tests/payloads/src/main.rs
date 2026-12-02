// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Bare-metal test payloads for hv's root partition, in the style of kvm-unit-tests (docs/PLAN.md
//! sections 4.3 and 8.2).
//!
//! The same image boots natively, through its PVH note (QEMU's `-kernel`), and as hv's root. It
//! prints on the console (`console`), and ends the run through QEMU's isa-debug-exit device
//! (`exit`).

#![no_std]
#![no_main]

mod boot;
mod console;
mod exit;
mod x86;

use core::panic::PanicInfo;

use crate::console::println;

/// The payload's Rust entry point, which the entry code calls on the boot stack with the boot
/// protocol and the address of its boot information.
extern "C" fn start(protocol: u32, _info: usize) -> ! {
    console::init(console::DEFAULT);
    println!("payloads: booted through protocol {protocol}");
    exit::exit(true)
}

#[panic_handler]
fn panic(info: &PanicInfo) -> ! {
    println!("payloads: {info}");
    exit::exit(false)
}
