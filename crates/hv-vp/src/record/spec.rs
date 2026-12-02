// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_virt::block::ControlBlock;

use super::*;

verus! {

impl<B: ControlBlock> Record<B> {
    /// The record can be an idle VP's: its control block is active on no CPU and clear, so any
    /// CPU may load it.
    pub open spec fn parked(&self) -> bool {
        &&& self.block.placement().cpu is None
        &&& !self.block.placement().launched
    }

    /// The record holds a child's VP, which runs only with the intercepts that a child can't turn
    /// off, with hv owning the child's bits of CR0 and CR4, and its task priority fits CR8.
    pub open spec fn wf(&self) -> bool {
        &&& self.block.placement().child
        &&& self.block.guest().intercepts.child_safe()
        &&& self.block.guest().child_owned()
        &&& self.cr8 < 16
    }
}

} // verus!
