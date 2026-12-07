// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: hv's takeover of a unit leaves its caches ready for the takeover's last invalidation
//! (`Iommu::ready`). The first, a global context-cache invalidation, empties the context-cache
//! (`Iommu::lemma_ready_begins`), and from then on fills from the tables that memory holds, and
//! evictions, keep it holding only entries that the tables give (`Iommu::lemma_ready_step`).

use super::*;

verus! {

impl<B: Bus, M: TableMem, A: FrameAlloc> Iommu<B, M, A> {
    /// Once unit `i` completes the first invalidation of hv's takeover of it, a global
    /// context-cache invalidation, its context-cache holds nothing, so its caches are ready for
    /// the last one.
    pub proof fn lemma_ready_begins(&self, i: int, pre: VtdCache, post: VtdCache)
        requires
            port::begins(pre, post),
        ensures
            self.ready(i, post),
    {
    }

    /// A fill of unit `i`'s caches from the tables that physical memory `pm` holds, or evictions
    /// from them, keep them ready for the last invalidation of hv's takeover of the unit: a fill
    /// adds only the context entry that `pm` gives the requester.
    pub proof fn lemma_ready_step(&self, i: int, pm: PhysMem, pre: VtdCache, post: VtdCache)
        requires
            self.ready(i, pre),
            agrees(pm, self.memory()) && port::fill(pm, self.unit_caps(i), pre, post) || vtd_evicts(
                pre,
                post,
            ),
        ensures
            self.ready(i, post),
    {
        let (caps, rta) = self.unit_caps(i);
        assert forall|c: ContextCached| #[trigger] post.context.contains(c) implies exists|
            pn: PhysMem,
        |
            agrees(pn, self.memory()) && #[trigger] context_may_cache(pn, caps, rta, c) by {
            if !pre.context.contains(c) {
                assert(context_may_cache(pm, caps, rta, c));
            }
        }
    }
}

} // verus!
