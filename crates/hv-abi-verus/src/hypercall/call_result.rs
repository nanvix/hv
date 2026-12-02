// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`CallResult`]'s associated constants.
use vstd::prelude::*;

use super::CallResult;

verus! {

pub const REPS_SHIFT: u32 = 32;

} // verus!

const _: () = assert!(REPS_SHIFT == CallResult::REPS_SHIFT);
