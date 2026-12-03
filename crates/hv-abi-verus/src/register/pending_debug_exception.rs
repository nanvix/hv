// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`PendingDebugException`]'s associated constants.
use vstd::prelude::*;

use super::PendingDebugException;

verus! {

pub const BREAKPOINTS: u64 = 0xf;

pub const SINGLE_STEP: u64 = 1 << 4;

} // verus!

const _: () = {
    assert!(BREAKPOINTS == PendingDebugException::BREAKPOINTS);
    assert!(SINGLE_STEP == PendingDebugException::SINGLE_STEP);
};
