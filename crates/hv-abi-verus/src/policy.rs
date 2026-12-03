// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`hv_abi::policy`] for verified crates: its types, and its constants as verified constants.
use vstd::prelude::*;

pub use hv_abi::policy::*;

pub mod call_code;
pub mod cpuid_entry;
#[cfg(verus_keep_ghost)]
mod spec;

verus! {

pub const SUPPORTED_CPUID_MAX: u32 = 256;

pub const SET_CPUID_MAX: u32 = 127;

pub const MSR_POLICY_MAX: u32 = 510;

pub const HANDLEABLE_MSRS: [u32; 16] = [
    0x174,
    0x175,
    0x176,
    0x1d9,
    0x277,
    0x48,
    0xda0,
    0xc000_0080,
    0xc000_0081,
    0xc000_0082,
    0xc000_0083,
    0xc000_0084,
    0xc000_0100,
    0xc000_0101,
    0xc000_0102,
    0xc000_0103,
];

} // verus!

const _: () = {
    assert!(SUPPORTED_CPUID_MAX == hv_abi::policy::SUPPORTED_CPUID_MAX);
    assert!(SET_CPUID_MAX == hv_abi::policy::SET_CPUID_MAX);
    assert!(MSR_POLICY_MAX == hv_abi::policy::MSR_POLICY_MAX);
    assert!(HANDLEABLE_MSRS.len() == hv_abi::policy::HANDLEABLE_MSRS.len());
    let mut i = 0;
    while i < HANDLEABLE_MSRS.len() {
        assert!(HANDLEABLE_MSRS[i] == hv_abi::policy::HANDLEABLE_MSRS[i]);
        i += 1;
    }
};
