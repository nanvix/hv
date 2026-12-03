// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Intercept filters (VMX: the MSR bitmap and the I/O bitmaps; SVM: the MSR and I/O permission
//! maps): which MSR accesses and which port I/O exit. A policy states them arch-neutrally; a
//! backend builds a filter from it, which control blocks share. The backend's filter exits on the
//! policy's MSRs where it can express them (`ControlBlock::msr_covered`) and on every other MSR,
//! and on the policy's ports. An access that a filter intercepts never runs natively, by the
//! hardware's semantics of its bitmaps.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod spec;

#[cfg(verus_only)]
use spec::Filter;

verus! {

/// Which MSR accesses and which ports exit, as a partition's policy decides.
pub trait FilterPolicy {
    spec fn view(&self) -> Filter;

    /// An access to `msr`, a write if `write`, exits.
    fn msr_exits(&self, msr: u32, write: bool) -> (r: bool)
        ensures
            r == (self.view().msr)(msr, write),
    ;

    /// An access to byte port `port` exits.
    fn port_exits(&self, port: u16) -> (r: bool)
        ensures
            r == (self.view().port)(port),
    ;
}

} // verus!
