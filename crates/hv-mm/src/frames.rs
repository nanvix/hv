// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's frames at run time (§4.5): the frame table once hv has booted, and the changes that
//! hypercalls make to it.

use vstd::prelude::*;

use crate::table::{Error, FrameTable, Owner};
#[cfg(verus_only)]
use crate::table::{PARTITIONS, build::spec::booting, spec::dynamic};
#[cfg(verus_only)]
use hv_spec::state::FrameState;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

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

    /// Shares root frame `frame` with child `child`, as a map hypercall does (§4.5). Fails,
    /// changing nothing, unless the frame is the root's.
    pub fn share(&mut self, frame: u64, child: u16) -> (result: Result<(), Error>)
        requires
            old(self).wf(),
            0 < child < PARTITIONS,
        ensures
            final(self).wf(),
            spec::moved(
                old(self)@,
                final(self)@,
                frame as nat,
                FrameState::Root,
                FrameState::Shared { child: child as nat },
                result,
            ),
    {
        self.change(frame, Owner::Root, Owner::Shared { child })
    }

    /// Returns `frame`, shared with child `child`, to the root alone, as an unmap hypercall does
    /// once no translation to the frame remains (§4.5). Fails, changing nothing, unless the frame
    /// is shared with `child`.
    pub fn unshare(&mut self, frame: u64, child: u16) -> (result: Result<(), Error>)
        requires
            old(self).wf(),
            child < PARTITIONS,
        ensures
            final(self).wf(),
            spec::moved(
                old(self)@,
                final(self)@,
                frame as nat,
                FrameState::Shared { child: child as nat },
                FrameState::Root,
                result,
            ),
    {
        self.change(frame, Owner::Shared { child }, Owner::Root)
    }

    /// Gives `frame` owner `to` if its owner is `from`, and fails otherwise.
    fn change(&mut self, frame: u64, from: Owner, to: Owner) -> (result: Result<(), Error>)
        requires
            old(self).wf(),
            from.wf(),
            to.wf(),
            dynamic(from@),
            dynamic(to@),
        ensures
            final(self).wf(),
            spec::moved(old(self)@, final(self)@, frame as nat, from@, to@, result),
    {
        if self.table.has(frame, from) {
            self.table.set(frame, to);
            Ok(())
        } else {
            Err(Error::Invalid)
        }
    }
}

} // verus!
