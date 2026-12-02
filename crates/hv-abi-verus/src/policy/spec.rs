// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The specifications of [`hv_abi::policy`]'s types: transparent, so Verus sees their fields.
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
pub struct ExSupportedCpuidHeader(hv_abi::policy::SupportedCpuidHeader);

#[verifier::external_type_specification]
pub struct ExCpuidQuery(hv_abi::policy::CpuidQuery);

#[verifier::external_type_specification]
pub struct ExCpuidResult(hv_abi::policy::CpuidResult);

#[verifier::external_type_specification]
pub struct ExVpCpuidHeader(hv_abi::policy::VpCpuidHeader);

#[verifier::external_type_specification]
pub struct ExCpuidEntry(hv_abi::policy::CpuidEntry);

#[verifier::external_type_specification]
pub struct ExMsrPolicyHeader(hv_abi::policy::MsrPolicyHeader);

#[verifier::external_type_specification]
pub struct ExMsrRange(hv_abi::policy::MsrRange);

} // verus!
