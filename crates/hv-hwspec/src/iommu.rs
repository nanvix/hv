// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The hardware's steps that hv-partition's IOMMU port names, over a vendor's model of an IOMMU
//! (docs/architecture/verification.md, "The IOMMU port over the vendors"). This module models no
//! hardware: its relations have no bodies. Each vendor's instance in hv-iommu binds them to
//! relations of the vendor's model: `vtd` and `iotlb`'s for VT-d, and `amdvi` and `amdvi::cache`'s
//! for AMD-Vi. Verus checks the instances against the lemmas stated over them, which rejects a
//! relation too weak for those lemmas, but not which relation stands for each step: that's a
//! trusted assumption (docs/TRUSTED.md).

#[cfg(verus_only)]
use crate::addr::{PhysAddr, PhysMem};
use vstd::prelude::*;

verus! {

/// A vendor's model of an IOMMU, as hv-partition's IOMMU port reads it: what the model reads of an
/// IOMMU's registers, what the IOMMU caches, and the hardware's steps over them.
pub trait IommuModel {
    /// What the model reads of an IOMMU's registers.
    type Caps;

    /// What an IOMMU caches.
    type Cache;

    /// Whether DMA through an IOMMU with registers `caps` and caches `cache`, which reads its tables
    /// from physical memory `pm`, may reach the frame that holds `pa`, for some request.
    spec fn dma_reaches(pm: PhysMem, caps: Self::Caps, cache: Self::Cache, pa: PhysAddr) -> bool;

    /// Whether `post` is `pre` with one entry added that an IOMMU with registers `caps` may fill
    /// from the tables that physical memory `pm` holds, which it may do at any time.
    spec fn fill(pm: PhysMem, caps: Self::Caps, pre: Self::Cache, post: Self::Cache) -> bool;

    /// Whether `post` keeps only entries that `pre` holds: an IOMMU may evict any entry at any
    /// time.
    spec fn evicts(pre: Self::Cache, post: Self::Cache) -> bool;

    /// Whether `post` can follow `pre` once an IOMMU with registers `caps` completes the drain's
    /// invalidation of the identity domain's entries: VT-d's domain-selective IOTLB invalidation,
    /// or AMD-Vi's INVALIDATE_IOMMU_PAGES over the whole domain.
    spec fn drained(caps: Self::Caps, pre: Self::Cache, post: Self::Cache) -> bool;

    /// A DMA request that an IOMMU admitted and hasn't completed: VT-d's `PendingDma` (§6.5.4),
    /// AMD-Vi's `AmdPendingDma` (48882 §2.4.11.2).
    type Pending;

    /// The frame that pending request `p` reaches.
    spec fn pending_frame(p: Self::Pending) -> nat;

    /// Whether an IOMMU with registers `caps` and caches `cache`, which reads its tables from
    /// physical memory `pm`, may admit `p`.
    spec fn admits(pm: PhysMem, caps: Self::Caps, cache: Self::Cache, p: Self::Pending) -> bool;

    /// Whether the drain's invalidation, once an IOMMU with registers `caps` completes it, has
    /// drained `p`.
    spec fn drain_covers(caps: Self::Caps, p: Self::Pending) -> bool;

    /// Whether `post` can follow `pre` once an IOMMU completes the first invalidation of boot's
    /// takeover of it: VT-d's global context-cache invalidation. AMD-Vi's takeover has only its
    /// last invalidation, so AMD-Vi's holds of any `pre` and `post`.
    spec fn begins(pre: Self::Cache, post: Self::Cache) -> bool;

    /// Whether the caches `cache` of an IOMMU with registers `caps`, whose tables memory `mem`
    /// holds, by address, are ready for the last invalidation of boot's takeover of it (`global`):
    /// VT-d's context-cache holds only entries that those tables give. AMD-Vi's last invalidation
    /// empties every cache, so AMD-Vi's always holds.
    spec fn ready(caps: Self::Caps, mem: Map<u64, Seq<u64>>, cache: Self::Cache) -> bool;

    /// Whether `post` can follow `pre` once an IOMMU with registers `caps` completes the last
    /// invalidation of boot's takeover of it, a global one: VT-d's global IOTLB invalidation, or
    /// AMD-Vi's INVALIDATE_IOMMU_ALL.
    spec fn global(caps: Self::Caps, pre: Self::Cache, post: Self::Cache) -> bool;
}

} // verus!
