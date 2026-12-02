// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`PendingException`]'s associated constants.
use vstd::prelude::*;

use super::PendingException;

verus! {

pub const PENDING: u128 = 1 << 0;

pub const DELIVER_ERROR_CODE: u128 = 1 << 8;

pub const VECTOR_SHIFT: u32 = 16;

pub const ERROR_CODE_SHIFT: u32 = 32;

pub const PARAMETER_SHIFT: u32 = 64;

} // verus!

const _: () = {
    assert!(PENDING == PendingException::PENDING);
    assert!(DELIVER_ERROR_CODE == PendingException::DELIVER_ERROR_CODE);
    assert!(VECTOR_SHIFT == PendingException::VECTOR_SHIFT);
    assert!(ERROR_CODE_SHIFT == PendingException::ERROR_CODE_SHIFT);
    assert!(PARAMETER_SHIFT == PendingException::PARAMETER_SHIFT);
};
