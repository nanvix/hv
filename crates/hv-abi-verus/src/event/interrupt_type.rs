// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`InterruptType`]'s associated constants.
use vstd::prelude::*;

use super::InterruptType;

verus! {

pub const FIXED: InterruptType = InterruptType(0);

pub const NMI: InterruptType = InterruptType(4);

} // verus!

const _: () = {
    assert!(FIXED.0 == InterruptType::FIXED.0);
    assert!(NMI.0 == InterruptType::NMI.0);
};
