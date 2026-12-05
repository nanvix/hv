// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`hv_abi::diag`] for verified crates: its types, and its constants as verified constants.
use vstd::prelude::*;

pub use hv_abi::diag::*;

pub mod call_code;
#[cfg(verus_keep_ghost)]
mod spec;
pub mod stats_scope;

verus! {

pub const LOG_READ_MAX: u32 = 4072;

pub const EXIT_REASONS: usize = 128;

pub const EXIT_OTHER: usize = 128;

} // verus!

const _: () = {
    assert!(LOG_READ_MAX == hv_abi::diag::LOG_READ_MAX);
    assert!(EXIT_REASONS == hv_abi::diag::EXIT_REASONS);
    assert!(EXIT_OTHER == hv_abi::diag::EXIT_OTHER);
};
