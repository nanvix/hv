// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The partition calls' [`CallCode`]s.
use vstd::prelude::*;

use hv_abi::hypercall::CallCode;

verus! {

pub const CREATE_PARTITION: CallCode = CallCode(0x0001);

pub const DELETE_PARTITION: CallCode = CallCode(0x0002);

pub const GET_PARTITION_PROPERTY: CallCode = CallCode(0x0003);

pub const SET_PARTITION_PROPERTY: CallCode = CallCode(0x0004);

pub const FINALIZE_PARTITION: CallCode = CallCode(0x0005);

} // verus!

const _: () = {
    assert!(CREATE_PARTITION.0 == CallCode::CREATE_PARTITION.0);
    assert!(DELETE_PARTITION.0 == CallCode::DELETE_PARTITION.0);
    assert!(GET_PARTITION_PROPERTY.0 == CallCode::GET_PARTITION_PROPERTY.0);
    assert!(SET_PARTITION_PROPERTY.0 == CallCode::SET_PARTITION_PROPERTY.0);
    assert!(FINALIZE_PARTITION.0 == CallCode::FINALIZE_PARTITION.0);
};
