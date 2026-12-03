// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`PendingInterruption`]'s associated constants.
use vstd::prelude::*;

use super::PendingInterruption;

verus! {

pub const PENDING: u64 = 1 << 0;

pub const TYPE_SHIFT: u32 = 1;

pub const DELIVER_ERROR_CODE: u64 = 1 << 4;

pub const VECTOR_SHIFT: u32 = 16;

pub const ERROR_CODE_SHIFT: u32 = 32;

pub const EXTERNAL_INTERRUPT: u8 = 0;

pub const NMI: u8 = 2;

pub const EXCEPTION: u8 = 3;

pub const SOFTWARE_INTERRUPT: u8 = 4;

pub const PRIVILEGED_SOFTWARE_EXCEPTION: u8 = 5;

pub const SOFTWARE_EXCEPTION: u8 = 6;

} // verus!

const _: () = {
    assert!(PENDING == PendingInterruption::PENDING);
    assert!(TYPE_SHIFT == PendingInterruption::TYPE_SHIFT);
    assert!(DELIVER_ERROR_CODE == PendingInterruption::DELIVER_ERROR_CODE);
    assert!(VECTOR_SHIFT == PendingInterruption::VECTOR_SHIFT);
    assert!(ERROR_CODE_SHIFT == PendingInterruption::ERROR_CODE_SHIFT);
    assert!(EXTERNAL_INTERRUPT == PendingInterruption::EXTERNAL_INTERRUPT);
    assert!(NMI == PendingInterruption::NMI);
    assert!(EXCEPTION == PendingInterruption::EXCEPTION);
    assert!(SOFTWARE_INTERRUPT == PendingInterruption::SOFTWARE_INTERRUPT);
    assert!(PRIVILEGED_SOFTWARE_EXCEPTION == PendingInterruption::PRIVILEGED_SOFTWARE_EXCEPTION);
    assert!(SOFTWARE_EXCEPTION == PendingInterruption::SOFTWARE_EXCEPTION);
};
