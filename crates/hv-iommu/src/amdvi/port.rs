// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! AMD-Vi's hardware steps, as hv-partition's `Iommu` port names them: AMD-Vi's model
//! (`AmdViModel`), hv-hwspec's `IommuModel` over what hv-hwspec's `amdvi` reads of an IOMMU's
//! registers (`AmdVi::hw`) and `amdvi::cache`'s caches, with `amdvi::cache`'s relations at those
//! registers, its pending requests (`AmdPendingDma`) among them. `AmdVi`'s lemmas that the port
//! forwards are stated over it. Verus checks those lemmas, so a relation too weak for them fails,
//! but not that each relation is the hardware's step: one stronger than it, such as `false`, still
//! verifies. Which relation stands for each step is a trusted assumption (docs/TRUSTED.md).

use hv_hwspec::amdvi::AmdViRegs;
use hv_hwspec::amdvi::cache::{AmdPendingDma, AmdViCache};
use hv_hwspec::iommu::IommuModel;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::amdvi::dte::DOMAIN;
#[cfg(verus_only)]
use hv_hwspec::addr::{PhysAddr, PhysMem, frame_number};
#[cfg(verus_only)]
use hv_hwspec::amdvi::AmdDmaRequest;
#[cfg(verus_only)]
use hv_hwspec::amdvi::cache::proofs::whole_domain;
#[cfg(verus_only)]
use hv_hwspec::amdvi::cache::{
    AmdViInvalidation, amdvi_evicts, amdvi_fill, amdvi_invalidate, dma_may_access, inv_drains,
};

verus! {

/// AMD-Vi's model of an IOMMU, as hv-partition's `Iommu` port takes it.
pub struct AmdViModel;

impl IommuModel for AmdViModel {
    type Caps = AmdViRegs;

    type Cache = AmdViCache;

    /// Some request may reach the frame under some DomainID (`amdvi::cache::dma_may_access`).
    open spec fn dma_reaches(
        pm: PhysMem,
        regs: AmdViRegs,
        cache: AmdViCache,
        pa: PhysAddr,
    ) -> bool {
        exists|req: AmdDmaRequest, domain: u64| #[trigger]
            dma_may_access(pm, regs, cache, req, domain, pa)
    }

    open spec fn fill(pm: PhysMem, regs: AmdViRegs, pre: AmdViCache, post: AmdViCache) -> bool {
        amdvi_fill(pm, regs, pre, post)
    }

    open spec fn evicts(pre: AmdViCache, post: AmdViCache) -> bool {
        amdvi_evicts(pre, post)
    }

    /// INVALIDATE_IOMMU_PAGES over the whole of the identity domain's DomainID, `dte::DOMAIN`: S
    /// and PDE set, GN clear, and address bits 62:12 set (§2.4.3).
    open spec fn drained(regs: AmdViRegs, pre: AmdViCache, post: AmdViCache) -> bool {
        amdvi_invalidate(pre, post, whole_domain(DOMAIN as u64))
    }

    type Pending = AmdPendingDma;

    open spec fn pending_frame(p: AmdPendingDma) -> nat {
        p.frame as nat
    }

    /// `p`'s request, under `p`'s DomainID, may access some address in `p`'s frame.
    open spec fn admits(pm: PhysMem, regs: AmdViRegs, cache: AmdViCache, p: AmdPendingDma) -> bool {
        exists|pa: PhysAddr|
            frame_number(pa) == p.frame && #[trigger] dma_may_access(
                pm,
                regs,
                cache,
                p.req,
                p.domain,
                pa,
            )
    }

    /// The drain's INVALIDATE_IOMMU_PAGES over the whole identity domain drains `p`, once the
    /// COMPLETION_WAIT after it completes (§2.4.11.2).
    open spec fn drain_covers(regs: AmdViRegs, p: AmdPendingDma) -> bool {
        inv_drains(whole_domain(DOMAIN as u64), p)
    }

    /// AMD-Vi's takeover of an IOMMU has only its last invalidation, which empties every cache
    /// (§2.4.8), so any two caches can stand for its first.
    open spec fn begins(pre: AmdViCache, post: AmdViCache) -> bool {
        true
    }

    /// The takeover's last invalidation empties every cache, whatever they held.
    open spec fn ready(regs: AmdViRegs, mem: Map<u64, Seq<u64>>, cache: AmdViCache) -> bool {
        true
    }

    /// INVALIDATE_IOMMU_ALL (§2.4.8).
    open spec fn global(regs: AmdViRegs, pre: AmdViCache, post: AmdViCache) -> bool {
        amdvi_invalidate(pre, post, AmdViInvalidation::All)
    }
}

} // verus!
