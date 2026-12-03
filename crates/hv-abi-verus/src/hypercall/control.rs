// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`Control`]'s associated constants.
use vstd::prelude::*;

use super::Control;

verus! {

pub const CODE: u64 = 0xffff;

pub const FAST: u64 = 1 << 16;

pub const REP_COUNT_SHIFT: u32 = 32;

pub const REP_START_SHIFT: u32 = 48;

pub const MAX_REPS: u16 = 0xfff;

pub const RESERVED: u64 = 0xf000_f000_fffe_0000;

} // verus!

const _: () = {
    assert!(CODE == Control::CODE);
    assert!(FAST == Control::FAST);
    assert!(REP_COUNT_SHIFT == Control::REP_COUNT_SHIFT);
    assert!(REP_START_SHIFT == Control::REP_START_SHIFT);
    assert!(MAX_REPS == Control::MAX_REPS);
    assert!(RESERVED == Control::RESERVED);
};
