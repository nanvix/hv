// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_virt::block::ControlBlock;
use hv_virt::caps::Caps;

use super::*;
use crate::directory::Records;
use crate::dispatch::CHILD_VPID;

verus! {

impl<B: ControlBlock> Record<B> {
    /// The record can be an idle VP's: its control block is active on no CPU and clear, so any
    /// CPU may load it.
    pub open spec fn parked(&self) -> bool {
        &&& self.block.placement().cpu is None
        &&& !self.block.placement().launched
    }

    /// The record reaches its XSAVE area and its CPUID table where hv reaches the frames of its
    /// pool, as `M` says, and its table's entries in use fit the table.
    pub open spec fn areas<M: Records<Self>>(&self) -> bool {
        &&& self.xsave_perm@.ptr() == M::page::<XsaveArea>(self.xsave as nat)
        &&& self.xsave_perm@.is_init()
        &&& self.cpuid_perm@.ptr() == M::page::<CpuidTable>(self.cpuid as nat)
        &&& self.cpuid_perm@.is_init()
        &&& self.cpuid_len <= CPUID_ENTRIES
    }

    /// The record reaches the same areas as `old`, whatever they hold now.
    pub open spec fn keeps_areas(&self, old: Self) -> bool {
        &&& self.xsave == old.xsave
        &&& self.xsave_perm@.ptr() == old.xsave_perm@.ptr()
        &&& self.xsave_perm@.is_init() == old.xsave_perm@.is_init()
        &&& self.cpuid == old.cpuid
        &&& self.cpuid_len == old.cpuid_len
        &&& self.cpuid_perm@.ptr() == old.cpuid_perm@.ptr()
        &&& self.cpuid_perm@.is_init() == old.cpuid_perm@.is_init()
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
