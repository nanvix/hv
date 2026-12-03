// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`TranslateResult`]'s associated constants.
use vstd::prelude::*;

use super::TranslateResult;

verus! {

pub const SUCCESS: TranslateResult = TranslateResult(0);

pub const PAGE_NOT_PRESENT: TranslateResult = TranslateResult(1);

pub const PRIVILEGE_VIOLATION: TranslateResult = TranslateResult(2);

pub const INVALID_PAGE_TABLE_FLAGS: TranslateResult = TranslateResult(3);

pub const GPA_UNMAPPED: TranslateResult = TranslateResult(4);

pub const GPA_NO_READ_ACCESS: TranslateResult = TranslateResult(5);

pub const GPA_NO_WRITE_ACCESS: TranslateResult = TranslateResult(6);

} // verus!

const _: () = {
    assert!(SUCCESS.0 == TranslateResult::SUCCESS.0);
    assert!(PAGE_NOT_PRESENT.0 == TranslateResult::PAGE_NOT_PRESENT.0);
    assert!(PRIVILEGE_VIOLATION.0 == TranslateResult::PRIVILEGE_VIOLATION.0);
    assert!(INVALID_PAGE_TABLE_FLAGS.0 == TranslateResult::INVALID_PAGE_TABLE_FLAGS.0);
    assert!(GPA_UNMAPPED.0 == TranslateResult::GPA_UNMAPPED.0);
    assert!(GPA_NO_READ_ACCESS.0 == TranslateResult::GPA_NO_READ_ACCESS.0);
    assert!(GPA_NO_WRITE_ACCESS.0 == TranslateResult::GPA_NO_WRITE_ACCESS.0);
};
