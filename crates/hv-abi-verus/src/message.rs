// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`hv_abi::message`] for verified crates: its types, and its constants as verified constants.
use vstd::prelude::*;

pub use hv_abi::message::*;

pub mod access_type;
pub mod execution_state;
pub mod message_type;
#[cfg(verus_keep_ghost)]
mod spec;

verus! {

pub const PAYLOAD_SIZE: usize = 240;

} // verus!

const _: () = assert!(PAYLOAD_SIZE == hv_abi::message::PAYLOAD_SIZE);
