// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`hv_abi::run_page`] for verified crates: its types, and its constants as verified constants.
use vstd::prelude::*;

pub use hv_abi::run_page::*;

pub mod register_page;
#[cfg(verus_keep_ghost)]
mod spec;

verus! {

pub const REGISTER_PAGE_VERSION: u16 = 1;

} // verus!

const _: () = assert!(REGISTER_PAGE_VERSION == hv_abi::run_page::REGISTER_PAGE_VERSION);
