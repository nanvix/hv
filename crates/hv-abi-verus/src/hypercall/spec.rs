// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The specifications of [`hv_abi::hypercall`]'s types: transparent, so Verus sees their fields.
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
pub struct ExControl(hv_abi::hypercall::Control);

#[verifier::external_type_specification]
pub struct ExCallResult(hv_abi::hypercall::CallResult);

#[verifier::external_type_specification]
pub struct ExStatus(hv_abi::hypercall::Status);

#[verifier::external_type_specification]
pub struct ExCallCode(hv_abi::hypercall::CallCode);

} // verus!
