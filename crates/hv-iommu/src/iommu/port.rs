// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VT-d's hardware steps, as hv-partition's `Iommu` port names them: what DMA may reach, a fill,
//! the drain's invalidation, the first and last invalidations of hv's takeover of a unit, caches
//! that are ready for the last, and a request that a unit admits and what the drain's
//! invalidation drains of it (`iotlb`'s `PendingDma`), each over a unit's registers
//! (`Iommu::unit_caps`: its capabilities and the root table's address) and hv-hwspec's `iotlb`. An
//! eviction is `iotlb`'s `vtd_evicts`. VT-d's model (`VtdModel`), hv-hwspec's `IommuModel` for
//! VT-d, takes each of them as the relation of the same name, and `Iommu`'s lemmas that the port
//! forwards are stated over it. Verus checks those lemmas, so a relation too weak for them fails,
//! but not that each relation is the hardware's step: one stronger than it, such as `false`, still
//! verifies. Which relation stands for each step is a trusted assumption (docs/TRUSTED.md).

use hv_hwspec::addr::PhysAddr;
use hv_hwspec::iommu::IommuModel;
use hv_hwspec::iotlb::{PendingDma, VtdCache};
use hv_hwspec::vtd::VtdCaps;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::context::ROOT_DID;
#[cfg(verus_only)]
use crate::descriptor::spec::drain_all;
#[cfg(verus_only)]
use hv_hwspec::addr::{PhysMem, frame_number};
#[cfg(verus_only)]
use hv_hwspec::iotlb::{
    ContextCached, ContextInvalidation, IotlbInvalidation, context_invalidate, context_may_cache,
    dma_may_access, iotlb_inv_drains, iotlb_invalidate, vtd_evicts, vtd_fill,
};
#[cfg(verus_only)]
use hv_hwspec::vtd::DmaRequest;
#[cfg(verus_only)]
use hv_paging::table::spec::agrees;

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

/// Whether a unit with registers `caps`, which caches `cache` and reads its tables from physical
/// memory `pm`, may admit pending request `p`: `p`'s request, with `p`'s domain-id, may access
/// some address in `p`'s frame.
pub open spec fn admits(
    pm: PhysMem,
    caps: (VtdCaps, PhysAddr),
    cache: VtdCache,
    p: PendingDma,
) -> bool {
    exists|pa: PhysAddr|
        frame_number(pa) == p.frame && #[trigger] dma_may_access(
            pm,
            caps.0,
            caps.1,
            cache,
            p.req,
            p.did,
            pa,
        )
}

/// Whether the drain's invalidation, the domain-selective IOTLB invalidation of the identity
/// domain's domain-id with both drain hints (`drain_all`), drains pending request `p` once a unit
/// with registers `caps` completes it.
pub open spec fn drain_covers(caps: (VtdCaps, PhysAddr), p: PendingDma) -> bool {
    iotlb_inv_drains(caps.0, IotlbInvalidation::Domain { did: ROOT_DID }, drain_all(), p)
}

/// Whether `post` can follow `pre` once a unit completes the first invalidation of hv's takeover
/// of it: the context-cache's global invalidation.
pub open spec fn begins(pre: VtdCache, post: VtdCache) -> bool {
    context_invalidate(pre, post, ContextInvalidation::Global)
}

/// Whether the caches `cache` of a unit with registers `caps`, whose tables memory `mem` holds,
/// are ready for the last invalidation of hv's takeover of it (`global`): its context-cache holds
/// only context entries that it read from the tables, each its requester's entry in some memory
/// that holds them.
pub open spec fn ready(
    caps: (VtdCaps, PhysAddr),
    mem: Map<u64, Seq<u64>>,
    cache: VtdCache,
) -> bool {
    forall|c: ContextCached| #[trigger]
        cache.context.contains(c) ==> exists|pn: PhysMem|
            agrees(pn, mem) && #[trigger] context_may_cache(pn, caps.0, caps.1, c)
}

/// Whether `post` can follow `pre` once a unit with registers `caps` completes the last
/// invalidation of hv's takeover of it: the IOTLB's global invalidation.
pub open spec fn global(caps: (VtdCaps, PhysAddr), pre: VtdCache, post: VtdCache) -> bool {
    iotlb_invalidate(caps.0, pre, post, IotlbInvalidation::Global)
}

/// VT-d's model of a unit, as hv-partition's `Iommu` port takes it: a unit's registers, `iotlb`'s
/// caches, and the relations above, with `vtd_evicts` as its evictions.
pub struct VtdModel;

impl IommuModel for VtdModel {
    type Caps = (VtdCaps, PhysAddr);

    type Cache = VtdCache;

    open spec fn dma_reaches(
        pm: PhysMem,
        caps: (VtdCaps, PhysAddr),
        cache: VtdCache,
        pa: PhysAddr,
    ) -> bool {
        self::dma_reaches(pm, caps, cache, pa)
    }

    open spec fn fill(
        pm: PhysMem,
        caps: (VtdCaps, PhysAddr),
        pre: VtdCache,
        post: VtdCache,
    ) -> bool {
        self::fill(pm, caps, pre, post)
    }

    open spec fn evicts(pre: VtdCache, post: VtdCache) -> bool {
        vtd_evicts(pre, post)
    }

    open spec fn drained(caps: (VtdCaps, PhysAddr), pre: VtdCache, post: VtdCache) -> bool {
        self::drained(caps, pre, post)
    }

    type Pending = PendingDma;

    open spec fn pending_frame(p: PendingDma) -> nat {
        p.frame as nat
    }

    open spec fn admits(
        pm: PhysMem,
        caps: (VtdCaps, PhysAddr),
        cache: VtdCache,
        p: PendingDma,
    ) -> bool {
        self::admits(pm, caps, cache, p)
    }

    open spec fn drain_covers(caps: (VtdCaps, PhysAddr), p: PendingDma) -> bool {
        self::drain_covers(caps, p)
    }

    open spec fn begins(pre: VtdCache, post: VtdCache) -> bool {
        self::begins(pre, post)
    }

    open spec fn ready(
        caps: (VtdCaps, PhysAddr),
        mem: Map<u64, Seq<u64>>,
        cache: VtdCache,
    ) -> bool {
        self::ready(caps, mem, cache)
    }

    open spec fn global(caps: (VtdCaps, PhysAddr), pre: VtdCache, post: VtdCache) -> bool {
        self::global(caps, pre, post)
    }
}

} // verus!
