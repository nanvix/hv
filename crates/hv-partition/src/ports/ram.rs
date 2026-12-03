// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The interface through which hv reads host RAM on a child's behalf, one 8-byte word at a time:
//! the memory that the guest page-table walker reads through a child's address space (`guest`).
//! hv's RAM is hv-paging's `DirectRam`, the loads through its direct map.

#[cfg(verus_only)]
use hv_hwspec::addr::PhysMem;
use hv_paging::mem::DirectRam;
use vstd::prelude::*;

verus! {

/// Host RAM as hv's reads of a child's memory load it, during one call: `words()` is what its
/// loads return. The child may write its memory between calls, and other CPUs may write it during
/// one, so the glue makes a fresh value for each call, and assumes that the loads of one value see
/// one snapshot of RAM (docs/TRUSTED.md). A hardware walk promises no more, and hv-spec leaves
/// `TranslateGva`'s output open, so nothing depends on that beyond the walk itself.
pub trait HostRam {
    /// The 8-byte value at each 8-byte-aligned host-physical address, as the loads return it.
    spec fn words(&self) -> PhysMem;

    /// Loads the 8 bytes at `addr`, an 8-byte-aligned host-physical address.
    fn load(&self, addr: u64) -> (value: u64)
        requires
            addr & 7 == 0,
            addr < 0x10_0000_0000_0000,
        ensures
            value == self.words()(addr),
    ;
}

impl HostRam for DirectRam {
    open spec fn words(&self) -> PhysMem {
        DirectRam::words(self)
    }

    fn load(&self, addr: u64) -> (value: u64) {
        DirectRam::load(self, addr)
    }
}

} // verus!
