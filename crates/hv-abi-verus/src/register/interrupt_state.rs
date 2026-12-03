// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`InterruptState`]'s associated constants.
use vstd::prelude::*;

use super::InterruptState;

verus! {

pub const INTERRUPT_SHADOW: u64 = 1 << 0;

pub const NMI_MASKED: u64 = 1 << 1;

} // verus!

const _: () = {
    assert!(INTERRUPT_SHADOW == InterruptState::INTERRUPT_SHADOW);
    assert!(NMI_MASKED == InterruptState::NMI_MASKED);
};
