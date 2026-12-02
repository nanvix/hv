// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`hv_abi::boot`] for verified crates: its types, and its constants as verified constants.
use vstd::prelude::*;

pub use hv_abi::boot::*;

pub mod log_level;
pub mod memory_descriptor;
pub mod memory_type;
pub mod pixel_format;
#[cfg(verus_keep_ghost)]
mod spec;

verus! {

pub const BOOT_INFO_MAGIC: u64 = 0x6e69_746f_6f62_7668;

pub const BOOT_INFO_VERSION: u32 = 2;

pub const PAGE_SIZE: u64 = 4096;

} // verus!

const _: () = {
    assert!(BOOT_INFO_MAGIC == hv_abi::boot::BOOT_INFO_MAGIC);
    assert!(BOOT_INFO_VERSION == hv_abi::boot::BOOT_INFO_VERSION);
    assert!(PAGE_SIZE == hv_abi::boot::PAGE_SIZE);
};
