// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Where hv reaches an event log's frame. Its field is private to this module, so `events` can't
//! move it: a `Log` reads its entries at the address that `Log::new`'s caller gave it.

use vstd::prelude::*;

verus! {

/// The virtual address at which hv reaches an event log's 4 KBytes.
pub struct Frame {
    va: usize,
}

impl Frame {
    /// # Safety
    ///
    /// As `Log::new`'s: `va` maps the log's frame, for as long as the log is used.
    pub unsafe fn new(va: usize) -> Frame {
        Frame { va }
    }

    /// The virtual address that `new` was given.
    pub fn va(&self) -> usize {
        self.va
    }
}

} // verus!
