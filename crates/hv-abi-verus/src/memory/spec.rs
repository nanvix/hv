// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The specifications of [`hv_abi::memory`]'s types: transparent, so Verus sees their fields.
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
pub struct ExDepositHeader(hv_abi::memory::DepositHeader);

#[verifier::external_type_specification]
pub struct ExWithdrawHeader(hv_abi::memory::WithdrawHeader);

#[verifier::external_type_specification]
pub struct ExGpaPagesHeader(hv_abi::memory::GpaPagesHeader);

#[verifier::external_type_specification]
pub struct ExAccess(hv_abi::memory::Access);

#[verifier::external_type_specification]
pub struct ExGpaMapping(hv_abi::memory::GpaMapping);

} // verus!
