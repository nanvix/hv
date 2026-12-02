// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP calls' [`CallCode`]s.
use vstd::prelude::*;

use hv_abi::hypercall::CallCode;

verus! {

pub const CREATE_VP: CallCode = CallCode(0x0201);

pub const DELETE_VP: CallCode = CallCode(0x0202);

pub const DISPATCH_VP: CallCode = CallCode(0x0203);

pub const GET_VP_REGISTERS: CallCode = CallCode(0x0204);

pub const SET_VP_REGISTERS: CallCode = CallCode(0x0205);

pub const GET_VP_STATE: CallCode = CallCode(0x0206);

pub const SET_VP_STATE: CallCode = CallCode(0x0207);

} // verus!

const _: () = {
    assert!(CREATE_VP.0 == CallCode::CREATE_VP.0);
    assert!(DELETE_VP.0 == CallCode::DELETE_VP.0);
    assert!(DISPATCH_VP.0 == CallCode::DISPATCH_VP.0);
    assert!(GET_VP_REGISTERS.0 == CallCode::GET_VP_REGISTERS.0);
    assert!(SET_VP_REGISTERS.0 == CallCode::SET_VP_REGISTERS.0);
    assert!(GET_VP_STATE.0 == CallCode::GET_VP_STATE.0);
    assert!(SET_VP_STATE.0 == CallCode::SET_VP_STATE.0);
};
