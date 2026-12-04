// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The policy calls' [`CallCode`]s.
use vstd::prelude::*;

use hv_abi::hypercall::CallCode;

verus! {

pub const GET_SUPPORTED_CPUID: CallCode = CallCode(0x0401);

pub const SET_VP_CPUID: CallCode = CallCode(0x0402);

pub const SET_MSR_POLICY: CallCode = CallCode(0x0403);

pub const SET_HYPERCALL_POLICY: CallCode = CallCode(0x0404);

} // verus!

const _: () = {
    assert!(GET_SUPPORTED_CPUID.0 == CallCode::GET_SUPPORTED_CPUID.0);
    assert!(SET_VP_CPUID.0 == CallCode::SET_VP_CPUID.0);
    assert!(SET_MSR_POLICY.0 == CallCode::SET_MSR_POLICY.0);
    assert!(SET_HYPERCALL_POLICY.0 == CallCode::SET_HYPERCALL_POLICY.0);
};
