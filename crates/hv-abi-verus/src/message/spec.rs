// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The specifications of [`hv_abi::message`]'s types: transparent, so Verus sees their fields.
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
pub struct ExMessage(hv_abi::message::Message);

#[verifier::external_type_specification]
pub struct ExMessageHeader(hv_abi::message::MessageHeader);

#[verifier::external_type_specification]
pub struct ExMessageType(hv_abi::message::MessageType);

#[verifier::external_type_specification]
pub struct ExInterceptHeader(hv_abi::message::InterceptHeader);

#[verifier::external_type_specification]
pub struct ExAccessType(hv_abi::message::AccessType);

#[verifier::external_type_specification]
pub struct ExExecutionState(hv_abi::message::ExecutionState);

#[verifier::external_type_specification]
pub struct ExIoPortIntercept(hv_abi::message::IoPortIntercept);

#[verifier::external_type_specification]
pub struct ExMemoryIntercept(hv_abi::message::MemoryIntercept);

#[verifier::external_type_specification]
pub struct ExMsrIntercept(hv_abi::message::MsrIntercept);

#[verifier::external_type_specification]
pub struct ExHypercallIntercept(hv_abi::message::HypercallIntercept);

#[verifier::external_type_specification]
pub struct ExInterruptionDeliverable(hv_abi::message::InterruptionDeliverable);

#[verifier::external_type_specification]
pub struct ExInvalidVpRegister(hv_abi::message::InvalidVpRegister);

#[verifier::external_type_specification]
pub struct ExApicEoi(hv_abi::message::ApicEoi);

} // verus!
