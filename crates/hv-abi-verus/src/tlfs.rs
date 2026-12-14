// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`hv_abi::tlfs`] for verified crates: its types, and its constants as verified constants.
use vstd::prelude::*;

pub use hv_abi::tlfs::*;

pub mod flush_flags;

verus! {

pub const VARIABLE_HEADER_SHIFT: u32 = 17;

pub const MAX_VARIABLE_HEADER: u16 = 0x3ff;

pub const FAST_PAIRS: usize = 7;

pub const FAST_PAIRS_32: usize = 1;

pub const SPARSE_4K: u64 = 0;

pub const REFERENCE_TIME_HZ: u64 = 10_000_000;

} // verus!

const _: () = {
    assert!(VARIABLE_HEADER_SHIFT == hv_abi::tlfs::VARIABLE_HEADER_SHIFT);
    assert!(MAX_VARIABLE_HEADER == hv_abi::tlfs::MAX_VARIABLE_HEADER);
    assert!(FAST_PAIRS == hv_abi::tlfs::FAST_PAIRS);
    assert!(FAST_PAIRS_32 == hv_abi::tlfs::FAST_PAIRS_32);
    assert!(SPARSE_4K == hv_abi::tlfs::SPARSE_4K);
    assert!(REFERENCE_TIME_HZ == hv_abi::tlfs::REFERENCE_TIME_HZ);
};
