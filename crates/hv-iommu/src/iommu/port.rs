// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VT-d's hardware steps, as hv-partition's `Iommu` port names them: what DMA may reach, a fill,
//! the drain's invalidation, and the first and last invalidations of hv's takeover of a unit, each
//! over a unit's registers (`Iommu::unit_caps`: its capabilities and the root table's address) and
//! hv-hwspec's `iotlb`. An eviction is `iotlb`'s `vtd_evicts`. hv's glue binds each of the port's
//! relations to the one of the same name here (docs/TRUSTED.md, "hv's root identity domain"), and
//! `Iommu`'s lemmas that the port forwards are stated over them.

use crate::context::ROOT_DID;
use hv_hwspec::addr::{PhysAddr, PhysMem};
use hv_hwspec::iotlb::{
    ContextInvalidation, IotlbInvalidation, VtdCache, context_invalidate, dma_may_access,
    iotlb_invalidate, vtd_fill,
};
use hv_hwspec::vtd::{DmaRequest, VtdCaps};
use vstd::prelude::*;

verus! {

/// Whether DMA through a unit with registers `caps`, which caches `cache` and reads its tables
/// from physical memory `pm`, may reach the frame that holds `pa`: for some request, with the tags
/// of some domain-id.
pub open spec fn dma_reaches(
    pm: PhysMem,
    caps: (VtdCaps, PhysAddr),
    cache: VtdCache,
    pa: PhysAddr,
) -> bool {
    exists|req: DmaRequest, did: u64| #[trigger]
        dma_may_access(pm, caps.0, caps.1, cache, req, did, pa)
}

/// Whether `post` is `pre` with one entry added that a unit with registers `caps` may fill from
/// the tables that physical memory `pm` holds.
pub open spec fn fill(
    pm: PhysMem,
    caps: (VtdCaps, PhysAddr),
    pre: VtdCache,
    post: VtdCache,
) -> bool {
    vtd_fill(pm, caps.0, caps.1, pre, post)
}

/// Whether `post` can follow `pre` once a unit with registers `caps` completes the drain's
/// invalidation: a domain-selective IOTLB invalidation of the identity domain's domain-id.
pub open spec fn drained(caps: (VtdCaps, PhysAddr), pre: VtdCache, post: VtdCache) -> bool {
    iotlb_invalidate(caps.0, pre, post, IotlbInvalidation::Domain { did: ROOT_DID })
}

/// Whether `post` can follow `pre` once a unit completes the first invalidation of hv's takeover
/// of it: the context-cache's global invalidation.
pub open spec fn begins(pre: VtdCache, post: VtdCache) -> bool {
    context_invalidate(pre, post, ContextInvalidation::Global)
}

/// Whether `post` can follow `pre` once a unit with registers `caps` completes the last
/// invalidation of hv's takeover of it: the IOTLB's global invalidation.
pub open spec fn global(caps: (VtdCaps, PhysAddr), pre: VtdCache, post: VtdCache) -> bool {
    iotlb_invalidate(caps.0, pre, post, IotlbInvalidation::Global)
}

} // verus!
