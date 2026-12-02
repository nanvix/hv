// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`hv_abi::vp`] for verified crates: its types, and its constants as verified constants.
use vstd::prelude::*;

pub use hv_abi::vp::*;

pub mod call_code;
pub mod dispatch_outcome;
#[cfg(verus_keep_ghost)]
mod spec;
pub mod state_type;

verus! {

pub const GET_REGISTERS_MAX: u32 = 256;

pub const SET_REGISTERS_MAX: u32 = 127;

pub const VP_STATE_MAX_PAGES: u32 = 509;

} // verus!

const _: () = {
    assert!(GET_REGISTERS_MAX == hv_abi::vp::GET_REGISTERS_MAX);
    assert!(SET_REGISTERS_MAX == hv_abi::vp::SET_REGISTERS_MAX);
    assert!(VP_STATE_MAX_PAGES == hv_abi::vp::VP_STATE_MAX_PAGES);
};
