// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The specifications of [`hv_abi::partition`]'s types: transparent, so Verus sees their fields.
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
pub struct ExPartitionId(hv_abi::partition::PartitionId);

#[verifier::external_type_specification]
pub struct ExProperty(hv_abi::partition::Property);

#[verifier::external_type_specification]
pub struct ExCreatePartitionInput(hv_abi::partition::CreatePartitionInput);

#[verifier::external_type_specification]
pub struct ExCreatePartitionOutput(hv_abi::partition::CreatePartitionOutput);

#[verifier::external_type_specification]
pub struct ExGetPropertyInput(hv_abi::partition::GetPropertyInput);

#[verifier::external_type_specification]
pub struct ExSetPropertyInput(hv_abi::partition::SetPropertyInput);

#[verifier::external_type_specification]
pub struct ExPropertyOutput(hv_abi::partition::PropertyOutput);

} // verus!
