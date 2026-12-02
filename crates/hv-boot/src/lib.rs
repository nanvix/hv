// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's verified boot steps (docs/architecture/boot.md): validating the BootInfo record that
//! hvloader hands over, and the boot-time allocator over hv's pool.

#![no_std]

pub mod bump;
pub mod bytes;
pub mod info;
pub mod map;
pub mod regions;
#[cfg(test)]
mod testing;
