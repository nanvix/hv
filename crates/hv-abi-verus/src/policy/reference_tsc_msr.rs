// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`ReferenceTscMsr`]'s associated constants.
use vstd::prelude::*;

use super::ReferenceTscMsr;

verus! {

pub const ENABLE: u64 = 1 << 0;

pub const RESERVED: u64 = 0xffe;

pub const PAGE_SHIFT: u32 = 12;

} // verus!

const _: () = {
    assert!(ENABLE == ReferenceTscMsr::ENABLE);
    assert!(RESERVED == ReferenceTscMsr::RESERVED);
    assert!(PAGE_SHIFT == ReferenceTscMsr::PAGE_SHIFT);
};
