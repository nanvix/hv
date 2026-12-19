// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`hv_abi::partition`] for verified crates: its types, and its constants as verified constants.
pub use hv_abi::partition::*;

pub mod call_code;
pub mod create_partition_input;
pub mod partition_id;
pub mod property;
#[cfg(verus_keep_ghost)]
mod spec;
