// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The specifications of [`hv_abi::run_page`]'s types: transparent, so Verus sees their fields.
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
pub struct ExControlPage(hv_abi::run_page::ControlPage);

#[verifier::external_type_specification]
pub struct ExRegisterPage(hv_abi::run_page::RegisterPage);

} // verus!
