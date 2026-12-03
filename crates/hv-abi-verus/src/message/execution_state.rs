// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`ExecutionState`]'s associated constants.
use vstd::prelude::*;

use super::ExecutionState;

verus! {

pub const CPL: u16 = 0b11;

pub const CR0_PE: u16 = 1 << 2;

pub const CR0_AM: u16 = 1 << 3;

pub const EFER_LMA: u16 = 1 << 4;

pub const INTERRUPTION_PENDING: u16 = 1 << 6;

pub const INTERRUPT_SHADOW: u16 = 1 << 12;

} // verus!

const _: () = {
    assert!(CPL == ExecutionState::CPL);
    assert!(CR0_PE == ExecutionState::CR0_PE);
    assert!(CR0_AM == ExecutionState::CR0_AM);
    assert!(EFER_LMA == ExecutionState::EFER_LMA);
    assert!(INTERRUPTION_PENDING == ExecutionState::INTERRUPTION_PENDING);
    assert!(INTERRUPT_SHADOW == ExecutionState::INTERRUPT_SHADOW);
};
