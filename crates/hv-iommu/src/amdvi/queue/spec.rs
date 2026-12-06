// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The command buffer's invalidations and COMPLETION_WAITs, and what a request keeps of the IOMMU.

use vstd::prelude::*;

use crate::amdvi::command::Command;
use crate::amdvi::command::spec::{Cmd, decode};
use crate::amdvi::unit::spec::slot;
use crate::amdvi::unit::{Hw, SLOTS};

verus! {

/// Command `c` is an invalidation: INVALIDATE_DEVTAB_ENTRY, INVALIDATE_IOMMU_PAGES, or
/// INVALIDATE_IOMMU_ALL.
pub open spec fn invalidation(c: Command) -> bool {
    decode(c) matches Some(Cmd::Inv(_))
}

/// The command buffer's frame, `frame`, holds the first `n` of `cmds` in the entries from entry
/// `start`.
pub open spec fn holds_from(frame: Seq<u64>, start: u64, cmds: Seq<Command>, n: int) -> bool {
    &&& frame.len() == 2 * SLOTS
    &&& forall|j: int|
        #![trigger cmds[j]]
        0 <= j < n ==> slot(frame, ((start + j) % SLOTS as int) as u64) == cmds[j]
}

/// `post` is `pre` with more commands handed to the IOMMU, and more of them finished: the rest of
/// the IOMMU's state is as it was.
pub open spec fn kept(pre: Hw, post: Hw) -> bool {
    &&& post == Hw { tail: post.tail, submitted: post.submitted, finished: post.finished, ..pre }
    &&& pre.submitted.len() <= post.submitted.len()
    &&& post.submitted.take(pre.submitted.len() as int) == pre.submitted
    &&& pre.finished.subset_of(post.finished)
}

} // verus!
