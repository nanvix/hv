// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's VP's record: its control block and the state that hv keeps beside it, in a frame of
//! hv's pool that the VP's slot names (`directory`). Whoever holds the VP's claim owns it.

use vstd::prelude::*;

#[cfg(verus_only)]
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;

#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// A child's VP's record.
pub struct Record<B> {
    /// The VP's control block (VMX: its VMCS shadow, with the registers that the VMCS lacks).
    pub block: B,
    /// The delivery that the VP's next entry makes first: one that an exit interrupted, or an
    /// exception that hv reflects or raises (the ABI's pending-interruption register).
    pub redo: Option<Injection>,
    /// The VP's task priority (CR8), from 0 to 15: virtual, since the root owns the physical one.
    pub cr8: u8,
}

impl<B> Record<B> {
    /// The record of a VP whose control block is `block`, with no delivery to redo and a task
    /// priority of 0.
    pub fn new(block: B) -> (r: Self)
        ensures
            r.block == block,
            r.redo is None,
            r.cr8 == 0,
    {
        Record { block, redo: None, cr8: 0 }
    }
}

} // verus!
