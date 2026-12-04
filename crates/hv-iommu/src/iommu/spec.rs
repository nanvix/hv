// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How hides and reveals change the memory of the domain's tables: one write at a time.

use super::*;

verus! {

impl<B: Bus, M: TableMem, A: FrameAlloc> Iommu<B, M, A> {
    /// What the memory of the domain's tables held after each change so far, in order.
    pub open(super) spec fn history(&self) -> Seq<Map<u64, Seq<u64>>> {
        self.domain.history()
    }

    /// What the memory of the domain's tables held before change `k` of `new`'s history, which
    /// follows this VT-d's: the domain's tables before the first one.
    pub open(super) spec fn before(&self, new: &Self, k: int) -> Map<u64, Seq<u64>>
        recommends
            self.history().len() <= k < new.history().len(),
    {
        self.domain.before(&new.domain, k)
    }

    /// `new` is this VT-d after hides and reveals (`kept_by`), whose writes to the domain's
    /// tables `Domain::written` accounts for one at a time.
    pub open(super) spec fn written(&self, new: &Self) -> bool {
        &&& self.kept_by(new)
        &&& self.domain.written(&new.domain)
    }
}

} // verus!
