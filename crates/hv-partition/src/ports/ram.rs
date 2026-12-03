// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The interface through which hv reads host RAM on a child's behalf, one 8-byte word at a time:
//! the memory that the guest page-table walker reads through a child's address space (`guest`).
//! hv's RAM is hv-paging's `DirectRam`, the loads through its direct map.

use hv_paging::mem::DirectRam;
use vstd::prelude::*;

verus! {

/// Host RAM as hv's reads of a child's memory load it. A load promises nothing about the value:
/// the child may write its memory between calls, and other CPUs may write it during one. Instead,
/// hv-guest's `Memo` loads each word at most once per call, so that a walk sees one memory.
pub trait HostRam {
    /// Loads the 8 bytes at `addr`, an 8-byte-aligned host-physical address.
    fn load(&self, addr: u64) -> (value: u64)
        requires
            addr & 7 == 0,
            addr < 0x10_0000_0000_0000,
    ;
}

impl HostRam for DirectRam {
    fn load(&self, addr: u64) -> (value: u64) {
        DirectRam::load(self, addr)
    }
}

} // verus!
