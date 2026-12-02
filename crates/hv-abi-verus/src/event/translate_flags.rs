// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`TranslateFlags`]'s associated constants.
use vstd::prelude::*;

use super::TranslateFlags;

verus! {

pub const VALIDATE_READ: TranslateFlags = TranslateFlags(1 << 0);

pub const VALIDATE_WRITE: TranslateFlags = TranslateFlags(1 << 1);

pub const VALIDATE_EXECUTE: TranslateFlags = TranslateFlags(1 << 2);

pub const PRIVILEGE_EXEMPT: TranslateFlags = TranslateFlags(1 << 3);

pub const SET_PAGE_TABLE_BITS: TranslateFlags = TranslateFlags(1 << 4);

pub const RESERVED: u64 = !(VALIDATE_READ.0 | VALIDATE_WRITE.0 | VALIDATE_EXECUTE.0
    | PRIVILEGE_EXEMPT.0 | SET_PAGE_TABLE_BITS.0);

} // verus!

const _: () = {
    assert!(VALIDATE_READ.0 == TranslateFlags::VALIDATE_READ.0);
    assert!(VALIDATE_WRITE.0 == TranslateFlags::VALIDATE_WRITE.0);
    assert!(VALIDATE_EXECUTE.0 == TranslateFlags::VALIDATE_EXECUTE.0);
    assert!(PRIVILEGE_EXEMPT.0 == TranslateFlags::PRIVILEGE_EXEMPT.0);
    assert!(SET_PAGE_TABLE_BITS.0 == TranslateFlags::SET_PAGE_TABLE_BITS.0);
    assert!(RESERVED == TranslateFlags::RESERVED);
};
