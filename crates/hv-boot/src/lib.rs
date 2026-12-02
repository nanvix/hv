// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's verified boot steps (docs/architecture/boot.md): the validation of the BootInfo record
//! that hvloader hands over, the boot-time allocator over hv's pool, and the Linux boot protocol
//! that starts the root kernel.

#![no_std]

extern crate alloc;

pub mod bump;
pub mod bytes;
pub mod info;
pub mod linux;
pub mod map;
pub mod regions;
#[cfg(test)]
mod testing;

// The static assertion's expansion has braces that rustc flags as unnecessary.
#[allow(unused_braces)]
mod width;
