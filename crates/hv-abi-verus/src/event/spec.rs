// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The specifications of [`hv_abi::event`]'s types: transparent, so Verus sees their fields.
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
pub struct ExTranslateGvaInput(hv_abi::event::TranslateGvaInput);

#[verifier::external_type_specification]
pub struct ExTranslateFlags(hv_abi::event::TranslateFlags);

#[verifier::external_type_specification]
pub struct ExTranslateGvaOutput(hv_abi::event::TranslateGvaOutput);

#[verifier::external_type_specification]
pub struct ExTranslateResult(hv_abi::event::TranslateResult);

#[verifier::external_type_specification]
pub struct ExAssertInterruptInput(hv_abi::event::AssertInterruptInput);

#[verifier::external_type_specification]
pub struct ExInterruptType(hv_abi::event::InterruptType);

#[verifier::external_type_specification]
pub struct ExAssertVirtualInterruptInput(hv_abi::event::AssertVirtualInterruptInput);

#[verifier::external_type_specification]
pub struct ExInterruptControl(hv_abi::event::InterruptControl);

} // verus!
