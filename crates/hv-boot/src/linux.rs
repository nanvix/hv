// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The Linux x86 boot protocol (`Documentation/arch/x86/boot.rst` in the kernel tree), through
//! which hv starts the root kernel directly, without a boot loader or UEFI.
//!
//! hv uses the 64-bit protocol: it reads the bzImage's setup header, copies the kernel's
//! protected-mode code to a load address that the header allows, fills in the boot parameters
//! (the "zero page"), and enters the kernel's 64-bit entry point in long mode with RSI pointing at
//! them.

pub mod block;
pub mod cmdline;
pub mod e820;
pub mod efi;
pub mod entry;
pub mod header;
pub mod layout;
pub mod memmap;
pub mod overlay;
pub mod params;
pub mod place;
pub mod screen;
