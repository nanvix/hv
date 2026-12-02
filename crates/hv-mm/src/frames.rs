// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's frames at run time (§4.5): the frame table once hv has booted, and the changes that
//! hypercalls make to it.

use vstd::prelude::*;

use crate::table::FrameTable;
#[cfg(verus_only)]
use crate::table::build::spec::booting;

#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// The frame table at run time, when frames move among the root, its children, and hv's pool.
pub struct Frames {
    table: FrameTable,
}

impl Frames {
    /// Starts run time with the table that hv's boot steps built, where every frame is still
    /// hv's, the root's, or reserved.
    pub fn new(table: FrameTable) -> (frames: Frames)
        requires
            table.wf(),
            booting(table@),
        ensures
            frames.wf(),
            frames@ == table@,
    {
        Frames { table }
    }

    /// The frame table, to look up owners.
    pub fn table(&self) -> (table: &FrameTable)
        requires
            self.wf(),
        ensures
            table.wf(),
            table@ == self@,
    {
        &self.table
    }
}

} // verus!
