// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`hv_abi::register`] for verified crates: its types, and its constants as verified constants.
pub use hv_abi::register::*;

pub mod held_events;
pub mod interrupt_state;
pub mod latched_init_sipi;
pub mod pending_debug_exception;
pub mod pending_exception;
pub mod pending_interruption;
pub mod register_name;
#[cfg(verus_keep_ghost)]
mod spec;
