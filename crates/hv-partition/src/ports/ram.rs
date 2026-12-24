// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The interface through which hv reads host RAM on a child's behalf, one 8-byte word at a time:
//! the memory that the guest page-table walker reads through a child's address space (`guest`).
//! hv's RAM is hv-paging's `DirectRam`, the loads through its direct map.

use hv_paging::mem::DirectRam;
use hv_spec::prim::{Gfn, Mapping};
use vstd::prelude::*;

#[cfg(verus_only)]
use super::spec::readable_at;

verus! {

/// Host RAM as hv's reads of a child's memory load it. A load promises nothing about the value:
/// the child may write its memory between calls, and other CPUs may write it during one. Instead,
/// hv-guest's `Memo` loads each word at most once per call, so that a walk sees one memory.
pub trait HostRam {
    /// Whether a load at `addr` gave `value`. Only `load_ram` shows it, so a reader that promises it
    /// can't make the value up. It says nothing about what the RAM holds, or when the load was: a
    /// value that a reader kept from an earlier call would do, but hv's keep none.
    spec fn gave(&self, addr: u64, value: u64) -> bool;

    /// Loads the 8 bytes at `addr`, an 8-byte-aligned host-physical address, which is where a
    /// child whose address space is `aspace` reads its guest address `gpa` (`spec::readable_at`).
    /// Its name is restricted, as `DirectRam`'s is (docs/TRUSTED.md): only `guest` calls it.
    fn load_ram(&self, addr: u64, aspace: Ghost<Map<Gfn, Mapping>>, gpa: Ghost<u64>) -> (value: u64)
        requires
            addr & 7 == 0,
            addr < 0x10_0000_0000_0000,
            readable_at(aspace@, gpa@, addr),
        ensures
            self.gave(addr, value),
    ;
}

impl HostRam for DirectRam {
    open spec fn gave(&self, addr: u64, value: u64) -> bool {
        DirectRam::gave(self, addr, value)
    }

    fn load_ram(&self, addr: u64, _aspace: Ghost<Map<Gfn, Mapping>>, _gpa: Ghost<u64>) -> u64 {
        DirectRam::load_ram(self, addr)
    }
}

} // verus!
