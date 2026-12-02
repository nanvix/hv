// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`hv_abi::memory`] for verified crates: its types, and its constants as verified constants.
use vstd::prelude::*;

pub use hv_abi::memory::*;

pub mod access;
pub mod call_code;
pub mod gpa_pages_header;
#[cfg(verus_keep_ghost)]
mod spec;

verus! {

pub const DEPOSIT_MAX_REPS: u16 = 511;

pub const WITHDRAW_MAX_REPS: u16 = 512;

pub const MAP_GPA_MAX_REPS: u16 = 509;

pub const QUERY_GPA_MAX_REPS: u16 = 512;

pub const LARGE_PAGE_PAGES: u64 = 512;

} // verus!

const _: () = {
    assert!(DEPOSIT_MAX_REPS == hv_abi::memory::DEPOSIT_MAX_REPS);
    assert!(WITHDRAW_MAX_REPS == hv_abi::memory::WITHDRAW_MAX_REPS);
    assert!(MAP_GPA_MAX_REPS == hv_abi::memory::MAP_GPA_MAX_REPS);
    assert!(QUERY_GPA_MAX_REPS == hv_abi::memory::QUERY_GPA_MAX_REPS);
    assert!(LARGE_PAGE_PAGES == hv_abi::memory::LARGE_PAGE_PAGES);
};
