// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`RegisterPage`]'s associated constants.
use vstd::prelude::*;

use super::RegisterPage;

verus! {

pub const DIRTY_GENERAL_PURPOSE: u32 = 1 << 0;

pub const DIRTY_INSTRUCTION_POINTER: u32 = 1 << 1;

pub const DIRTY_XMM: u32 = 1 << 2;

pub const DIRTY_SEGMENTS: u32 = 1 << 3;

pub const DIRTY_FLAGS: u32 = 1 << 4;

pub const DIRTY_RESERVED: u32 = !0b1_1111;

} // verus!

const _: () = {
    assert!(DIRTY_GENERAL_PURPOSE == RegisterPage::DIRTY_GENERAL_PURPOSE);
    assert!(DIRTY_INSTRUCTION_POINTER == RegisterPage::DIRTY_INSTRUCTION_POINTER);
    assert!(DIRTY_XMM == RegisterPage::DIRTY_XMM);
    assert!(DIRTY_SEGMENTS == RegisterPage::DIRTY_SEGMENTS);
    assert!(DIRTY_FLAGS == RegisterPage::DIRTY_FLAGS);
    assert!(DIRTY_RESERVED == RegisterPage::DIRTY_RESERVED);
};
