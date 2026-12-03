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

} // verus!

const _: () = {
    assert!(SUPPORTED_CPUID_MAX == hv_abi::policy::SUPPORTED_CPUID_MAX);
    assert!(SET_CPUID_MAX == hv_abi::policy::SET_CPUID_MAX);
    assert!(MSR_POLICY_MAX == hv_abi::policy::MSR_POLICY_MAX);
};
