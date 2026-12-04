// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`HypercallMsr`]'s associated constants.
use vstd::prelude::*;

use super::HypercallMsr;

verus! {

pub const ENABLE: u64 = 1 << 0;

pub const LOCKED: u64 = 1 << 1;

pub const RESERVED: u64 = 0xffc;

pub const PAGE_SHIFT: u32 = 12;

} // verus!

const _: () = {
    assert!(ENABLE == HypercallMsr::ENABLE);
    assert!(LOCKED == HypercallMsr::LOCKED);
    assert!(RESERVED == HypercallMsr::RESERVED);
    assert!(PAGE_SHIFT == HypercallMsr::PAGE_SHIFT);
};
