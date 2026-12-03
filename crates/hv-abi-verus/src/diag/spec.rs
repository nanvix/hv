// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The specifications of [`hv_abi::diag`]'s types: transparent, so Verus sees their fields.
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
pub struct ExLogReadInput(hv_abi::diag::LogReadInput);

#[verifier::external_type_specification]
pub struct ExLogReadHeader(hv_abi::diag::LogReadHeader);

#[verifier::external_type_specification]
pub struct ExStatsInput(hv_abi::diag::StatsInput);

#[verifier::external_type_specification]
pub struct ExStatsScope(hv_abi::diag::StatsScope);

#[verifier::external_type_specification]
pub struct ExHvStats(hv_abi::diag::HvStats);

#[verifier::external_type_specification]
pub struct ExPartitionStats(hv_abi::diag::PartitionStats);

#[verifier::external_type_specification]
pub struct ExVpStats(hv_abi::diag::VpStats);

#[verifier::external_type_specification]
pub struct ExExitStats(hv_abi::diag::ExitStats);

#[verifier::external_type_specification]
pub struct ExExitCounts(hv_abi::diag::ExitCounts);

#[verifier::external_type_specification]
pub struct ExFrameStats(hv_abi::diag::FrameStats);

} // verus!
