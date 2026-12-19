// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`InterruptControl`]'s associated constants.
use vstd::prelude::*;

use super::InterruptControl;

verus! {

pub const TYPE: u64 = 0xffff_ffff;

pub const LEVEL_TRIGGERED: u64 = 1 << 32;

pub const LOGICAL_DESTINATION: u64 = 1 << 33;

pub const RESERVED: u64 = !0x3_ffff_ffff;

} // verus!

const _: () = {
    assert!(TYPE == InterruptControl::TYPE);
    assert!(LEVEL_TRIGGERED == InterruptControl::LEVEL_TRIGGERED);
    assert!(LOGICAL_DESTINATION == InterruptControl::LOGICAL_DESTINATION);
    assert!(RESERVED == InterruptControl::RESERVED);
};
