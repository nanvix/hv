// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`hv_abi::event`] for verified crates: its types, and its constants as verified constants.
pub use hv_abi::event::*;

pub mod call_code;
pub mod interrupt_control;
pub mod interrupt_type;
#[cfg(verus_keep_ghost)]
mod spec;
pub mod translate_flags;
pub mod translate_result;
