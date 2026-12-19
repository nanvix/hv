// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The specifications of [`hv_abi::vp`]'s types: transparent, so Verus sees their fields.
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
pub struct ExVpIndex(hv_abi::vp::VpIndex);

#[verifier::external_type_specification]
pub struct ExCreateVpInput(hv_abi::vp::CreateVpInput);

#[verifier::external_type_specification]
pub struct ExDispatchOutcome(hv_abi::vp::DispatchOutcome);

#[verifier::external_type_specification]
pub struct ExWakeSet(hv_abi::vp::WakeSet);

#[verifier::external_type_specification]
pub struct ExVpRegistersHeader(hv_abi::vp::VpRegistersHeader);

#[verifier::external_type_specification]
pub struct ExStateType(hv_abi::vp::StateType);

#[verifier::external_type_specification]
pub struct ExVpStateHeader(hv_abi::vp::VpStateHeader);

#[verifier::external_type_specification]
pub struct ExVpStateOutput(hv_abi::vp::VpStateOutput);

#[verifier::external_type_specification]
pub struct ExInterruptControllerState(hv_abi::vp::InterruptControllerState);

} // verus!
