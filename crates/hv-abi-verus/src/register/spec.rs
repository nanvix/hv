// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The specifications of [`hv_abi::register`]'s types: transparent, so Verus sees their fields.
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
pub struct ExRegisterName(hv_abi::register::RegisterName);

#[verifier::external_type_specification]
pub struct ExRegisterAssoc(hv_abi::register::RegisterAssoc);

#[verifier::external_type_specification]
pub struct ExSegmentRegister(hv_abi::register::SegmentRegister);

#[verifier::external_type_specification]
pub struct ExTableRegister(hv_abi::register::TableRegister);

#[verifier::external_type_specification]
pub struct ExPendingInterruption(hv_abi::register::PendingInterruption);

#[verifier::external_type_specification]
pub struct ExInterruptState(hv_abi::register::InterruptState);

#[verifier::external_type_specification]
pub struct ExPendingException(hv_abi::register::PendingException);

} // verus!
