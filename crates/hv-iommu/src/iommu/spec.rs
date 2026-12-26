// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How hides and reveals change the memory of the domain's tables: one write at a time. What
//! DMA may reach through a unit's caches. What hv-partition's `Iommu` port reads of a unit: its
//! registers, and whether its caches are ready for the last invalidation of hv's takeover of it.

use super::port::VtdModel;
use super::*;
use crate::cache::{cache_ok, tables_ok};
use hv_hwspec::addr::PhysAddr;
use hv_hwspec::iommu::IommuModel;
use hv_hwspec::iotlb::VtdCache;
use hv_hwspec::vtd::VtdCaps;

verus! {

impl<B: Bus, M: TableMem, A: FrameAlloc> Iommu<B, M, A> {
    /// The frames of every table that the units walk: `memory()` holds each at its address.
    pub open spec fn tables(&self) -> Set<nat> {
        Set::<nat>::range(0, 0x10_0000_0000_0000).filter(
            |f: nat| self.memory().contains_key((f * 0x1000) as u64),
        )
    }

    /// Unit `i`'s registers, as hv-hwspec's `vtd` and `iotlb` read them: its capabilities, and the
    /// address of the root table that it translates with, which every unit shares.
    pub open spec fn unit_caps(&self, i: int) -> (VtdCaps, PhysAddr) {
        (self.units()[i].spec_caps()@, self.spec_root())
    }

    /// Unit `i`'s caches `cache` are ready for the last invalidation of hv's takeover of it, as
    /// VT-d's model has it (`port::ready`), with the unit's registers and the tables' memory.
    pub open spec fn ready(&self, i: int, cache: VtdCache) -> bool {
        VtdModel::ready(self.unit_caps(i), self.memory(), cache)
    }

    /// Unit `i`'s caches `cache`, through which it reads physical memory `pm`, hold only what hv
    /// allows (`cache::cache_ok`): DMA through them reaches only the frames that the domain maps
    /// and those hidden since the last drain (`lemma_dma_reach`).
    pub open spec fn dma_ok(&self, pm: PhysMem, i: int, cache: VtdCache) -> bool {
        cache_ok(
            pm,
            self.units()[i].spec_caps()@,
            self.spec_root(),
            cache,
            self.mapped() + self.stale(),
        )
    }

    /// Unit `i`'s caches `cache`, through which it reads physical memory `pm`, hold only what hv
    /// allows for the frames in `allowed`, and `pm` holds tables like hv's, through which DMA
    /// reaches only those frames: what DMA may reach partway through a hide or a reveal.
    pub open spec fn dma_within(
        &self,
        pm: PhysMem,
        i: int,
        cache: VtdCache,
        allowed: Set<nat>,
    ) -> bool {
        let (caps, rta) = self.unit_caps(i);
        cache_ok(pm, caps, rta, cache, allowed) && tables_ok(pm, caps, rta, allowed)
    }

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
