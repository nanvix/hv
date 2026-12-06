// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the events at a block's entries and exits are (`events`).

use hv_virt::event::Injection;
use hv_virt::exit::Exit;
use hv_virt::guest::spec::Guest;
use vstd::prelude::*;

verus! {

/// The event whose delivery an exit with EXITINTINFO `exitintinfo` interrupted: none, for now.
pub open spec fn interrupted(exitintinfo: u64) -> Option<Injection> {
    None
}

/// The window that an exit with code `code` reports open: none, for now.
pub open spec fn window_exit(code: u64) -> Option<Exit> {
    None
}

/// The virtual-interrupt word (060h) with which guest `g`'s block enters: 0, for now.
pub open spec fn virtual_interrupt(g: Guest) -> u64 {
    0
}

/// What guest `g`'s entry adds to the intercept vectors at 00Ch and 010h for the windows that its
/// plan asks for: nothing, for now.
pub open spec fn window_intercepts(g: Guest) -> (u32, u32) {
    (0, 0)
}

} // verus!
