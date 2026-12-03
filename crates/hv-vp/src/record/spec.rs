// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_virt::block::ControlBlock;
use hv_virt::caps::Caps;

use super::*;
use crate::dispatch::CHILD_VPID;

verus! {

impl<B: ControlBlock> Record<B> {
    /// The record can be an idle VP's: its control block is active on no CPU and clear, so any
    /// CPU may load it.
    pub open spec fn parked(&self) -> bool {
        &&& self.block.placement().cpu is None
        &&& !self.block.placement().launched
    }

    /// The record holds a child's VP, which runs only with the intercepts that a child can't turn
    /// off, with hv owning the child's bits of CR0 and CR4, and under the children's VP tag, which
    /// a dispatch flushes on its CPU (`dispatch::CHILD_VPID`); and its task priority fits CR8.
    pub open spec fn wf(&self) -> bool {
        &&& self.block.placement().child
        &&& self.block.guest().intercepts.child_safe()
        &&& self.block.guest().child_owned()
        &&& self.block.guest().vp_tag == CHILD_VPID
        &&& self.cr8 < 16
    }

    /// The record is an idle VP's that CPUs with capabilities `caps` can run: what the directory
    /// says of every parked record.
    pub open spec fn idle(&self, caps: Caps) -> bool {
        &&& self.parked()
        &&& self.wf()
        &&& caps.allows(self.block.guest().intercepts)
    }
}

} // verus!
