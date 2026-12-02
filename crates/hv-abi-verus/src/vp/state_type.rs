// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`StateType`]'s associated constants.
use vstd::prelude::*;

use super::StateType;

verus! {

pub const XSAVE: StateType = StateType(1);

pub const APIC: StateType = StateType(2);

} // verus!

const _: () = {
    assert!(XSAVE.0 == StateType::XSAVE.0);
    assert!(APIC.0 == StateType::APIC.0);
};
