// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`InterruptType`]'s associated constants.
use vstd::prelude::*;

use super::InterruptType;

verus! {

pub const FIXED: InterruptType = InterruptType(0);

pub const LOWEST_PRIORITY: InterruptType = InterruptType(1);

pub const NMI: InterruptType = InterruptType(4);

pub const LOCAL_INT0: InterruptType = InterruptType(8);

pub const LOCAL_INT1: InterruptType = InterruptType(9);

} // verus!

const _: () = {
    assert!(FIXED.0 == InterruptType::FIXED.0);
    assert!(LOWEST_PRIORITY.0 == InterruptType::LOWEST_PRIORITY.0);
    assert!(NMI.0 == InterruptType::NMI.0);
    assert!(LOCAL_INT0.0 == InterruptType::LOCAL_INT0.0);
    assert!(LOCAL_INT1.0 == InterruptType::LOCAL_INT1.0);
};
