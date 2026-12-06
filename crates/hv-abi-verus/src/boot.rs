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

pub const BOOT_INFO_VERSION: u32 = 5;

pub const PAGE_SIZE: u64 = 4096;

pub const DEFAULT_PARTITIONS: u32 = 256;

pub const MAX_PARTITIONS: u32 = 0x4000;

pub const PARTITION_BYTES: u64 = 104 << 10;

pub const PERSISTENT_LOG_PAGES: u64 = 17;

pub const DEFAULT_PANIC_SECONDS: u16 = 30;

} // verus!

const _: () = {
    assert!(BOOT_INFO_MAGIC == hv_abi::boot::BOOT_INFO_MAGIC);
    assert!(BOOT_INFO_VERSION == hv_abi::boot::BOOT_INFO_VERSION);
    assert!(PAGE_SIZE == hv_abi::boot::PAGE_SIZE);
    assert!(DEFAULT_PARTITIONS == hv_abi::boot::DEFAULT_PARTITIONS);
    assert!(MAX_PARTITIONS == hv_abi::boot::MAX_PARTITIONS);
    assert!(PARTITION_BYTES == hv_abi::boot::PARTITION_BYTES);
    assert!(PERSISTENT_LOG_PAGES == hv_abi::boot::PERSISTENT_LOG_PAGES);
    assert!(DEFAULT_PANIC_SECONDS == hv_abi::boot::DEFAULT_PANIC_SECONDS);
};
