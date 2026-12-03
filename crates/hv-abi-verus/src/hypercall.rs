// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`hv_abi::hypercall`] for verified crates: its types, and its constants as verified constants.
use vstd::prelude::*;

pub use hv_abi::hypercall::*;

pub mod call_result;
pub mod control;
#[cfg(verus_keep_ghost)]
mod spec;
pub mod status;

verus! {

pub const PAGE_SIZE: usize = 4096;

} // verus!

const _: () = assert!(PAGE_SIZE == hv_abi::hypercall::PAGE_SIZE);
