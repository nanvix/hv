// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`hv_abi::discovery`] for verified crates: its types, and its constants as verified constants.
use vstd::prelude::*;

pub use hv_abi::discovery::*;

pub mod fast_paths;
pub mod features;
pub mod privileges;
#[cfg(verus_keep_ghost)]
mod spec;

verus! {

pub const LEAF_VENDOR: u32 = 0x4000_0000;

pub const LEAF_VERSION: u32 = 0x4000_0001;

pub const LEAF_FEATURES: u32 = 0x4000_0002;

pub const LEAF_PRIVILEGES: u32 = 0x4000_0003;

pub const LEAF_LIMITS: u32 = 0x4000_0004;

pub const LEAF_TSC_FREQUENCY: u32 = 0x4000_0005;

pub const LEAF_FAST_PATHS: u32 = 0x4000_0006;

pub const LEAF_MAX: u32 = 0x4000_0005;

pub const SIGNATURE: [u32; 3] = [0x766e_614e, 0x6820_7869, 0x0000_0076];

pub const VERSION: u32 = 0;

pub const MAX_VPS: u32 = 256;

pub const GUEST_WIDTH: u32 = 48;

} // verus!

const _: () = {
    assert!(LEAF_VENDOR == hv_abi::discovery::LEAF_VENDOR);
    assert!(LEAF_VERSION == hv_abi::discovery::LEAF_VERSION);
    assert!(LEAF_FEATURES == hv_abi::discovery::LEAF_FEATURES);
    assert!(LEAF_PRIVILEGES == hv_abi::discovery::LEAF_PRIVILEGES);
    assert!(LEAF_LIMITS == hv_abi::discovery::LEAF_LIMITS);
    assert!(LEAF_TSC_FREQUENCY == hv_abi::discovery::LEAF_TSC_FREQUENCY);
    assert!(LEAF_FAST_PATHS == hv_abi::discovery::LEAF_FAST_PATHS);
    assert!(LEAF_MAX == hv_abi::discovery::LEAF_MAX);
    assert!(SIGNATURE[0] == hv_abi::discovery::SIGNATURE[0]);
    assert!(SIGNATURE[1] == hv_abi::discovery::SIGNATURE[1]);
    assert!(SIGNATURE[2] == hv_abi::discovery::SIGNATURE[2]);
    assert!(VERSION == hv_abi::discovery::VERSION);
    assert!(MAX_VPS == hv_abi::discovery::MAX_VPS);
    assert!(GUEST_WIDTH == hv_abi::discovery::GUEST_WIDTH);
};
