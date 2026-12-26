// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's verified boot steps (docs/architecture/boot.md): the validation of the BootInfo record
//! that hvloader hands over, the boot-time allocator over hv's pool, the checks of the platform's
//! lock bits, of the CPU features that write memory by themselves, and of the bootstrap processor's
//! x2APIC, and the Linux boot protocol that starts the root kernel.

#![no_std]

extern crate alloc;

pub mod apic;
pub mod bump;
pub mod bytes;
pub mod info;
pub mod linux;
pub mod locks;
pub mod map;
pub mod regions;
#[cfg(test)]
mod testing;
