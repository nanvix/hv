// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The specifications of [`hv_abi::discovery`]'s types: transparent, so Verus sees their fields.
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
pub struct ExFeatures(hv_abi::discovery::Features);

#[verifier::external_type_specification]
pub struct ExPrivileges(hv_abi::discovery::Privileges);

} // verus!
