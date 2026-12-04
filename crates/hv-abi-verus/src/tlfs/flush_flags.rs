// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`FlushFlags`]'s associated constants.
use vstd::prelude::*;

use super::FlushFlags;

verus! {

pub const ALL_PROCESSORS: u64 = 1 << 0;

pub const ALL_VIRTUAL_ADDRESS_SPACES: u64 = 1 << 1;

pub const NON_GLOBAL_MAPPINGS_ONLY: u64 = 1 << 2;

pub const USE_EXTENDED_RANGE_FORMAT: u64 = 1 << 3;

pub const USE_TARGET_VTL: u64 = 1 << 4;

pub const TARGET_VTL_0: u64 = 1 << 8;

pub const TARGET_VTL_1: u64 = 1 << 9;

pub const REFUSED: u64 = 0xffff_ffff_ffff_fee0;

} // verus!

const _: () = {
    assert!(ALL_PROCESSORS == FlushFlags::ALL_PROCESSORS);
    assert!(ALL_VIRTUAL_ADDRESS_SPACES == FlushFlags::ALL_VIRTUAL_ADDRESS_SPACES);
    assert!(NON_GLOBAL_MAPPINGS_ONLY == FlushFlags::NON_GLOBAL_MAPPINGS_ONLY);
    assert!(USE_EXTENDED_RANGE_FORMAT == FlushFlags::USE_EXTENDED_RANGE_FORMAT);
    assert!(USE_TARGET_VTL == FlushFlags::USE_TARGET_VTL);
    assert!(TARGET_VTL_0 == FlushFlags::TARGET_VTL_0);
    assert!(TARGET_VTL_1 == FlushFlags::TARGET_VTL_1);
    assert!(REFUSED == FlushFlags::REFUSED);
};
