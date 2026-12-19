// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about DMA translation by an AMD IOMMU: a device whose entry is invalid reaches every
//! address untranslated, so each device's entry must be valid; with the exclusion range off, a
//! valid entry without I, and translation on, a request reaches only what the page tables map for
//! it; and with guest translation and the exclusion range off, a request with a PASID TLP prefix
//! from a device whose entry is valid reaches nothing.

use vstd::prelude::*;

use super::*;

verus! {

/// A request that is neither pretranslated nor tagged with a PASID, from a device within the
/// device table whose entry has V clear, reaches its address untranslated, whatever the entry's
/// other fields say.
pub proof fn lemma_invalid_entry_passes(mem: PhysMem, regs: AmdViRegs, req: AmdDmaRequest)
    requires
        dte(mem, regs, req.device_id) matches Some(d) && !dte_v(d),
        !req.pretranslated,
        !req.pasid,
    ensures
        outcome(mem, regs, req) == Some(AmdDmaOutcome::Access(req.addr)),
{
}

/// With the exclusion range off, a request that is neither pretranslated nor tagged with a PASID,
/// from a device whose valid entry turns translation on (TV and a nonzero Mode), reaches an
/// address only through a walk of its page tables that grants the request: the translated
/// address, within the page that the walk found. A pretranslated request from such a device, with
/// I clear in its entry, reaches no address this way: its outcome isn't an `Access`, though it may
/// be `Message` in the interrupt range or in the MSI window that the IOMMU takes as interrupts. A
/// request with a PASID gets no `Access` outcome either, which isn't isolation: with GTEn set, its
/// outcome is left open (`None`), and only with GTEn clear is it blocked (`lemma_pasid_blocked`).
pub proof fn lemma_access_is_translated(
    mem: PhysMem,
    regs: AmdViRegs,
    req: AmdDmaRequest,
    pa: PhysAddr,
)
    requires
        dte(mem, regs, req.device_id) matches Some(d) && dte_v(d) && dte_tv(d) && dte_mode(d) != 0
            && !dte_iotlb(d),
        !bit(regs.excl_base, 0),
        outcome(mem, regs, req) == Some(AmdDmaOutcome::Access(pa)),
    ensures
        !req.pretranslated,
        !req.pasid,
        dte(mem, regs, req.device_id) matches Some(d) && io_walk(
            mem,
            regs,
            d,
            req.addr,
        ) matches IoWalk::Translated(t) && amd_dma_allows(t.perms, req.kind) && pa == t.page
            | t.size.offset(req.addr),
{
}

/// With guest translation off (GTEn clear) and the exclusion range off, a request with a PASID TLP
/// prefix is blocked, whatever its address, from a device beyond the device table, and from one
/// whose entry is valid, whatever else the entry sets: the IOMMU doesn't process the prefix, so it
/// aborts the request as invalid (§2.2.7.7, §2.5.9, Tables 50 and 64).
pub proof fn lemma_pasid_blocked(mem: PhysMem, regs: AmdViRegs, req: AmdDmaRequest)
    requires
        req.pasid,
        !regs.gt_en,
        !bit(regs.excl_base, 0),
        dte(mem, regs, req.device_id) matches Some(d) ==> dte_v(d),
    ensures
        outcome(mem, regs, req) == Some(AmdDmaOutcome::Blocked),
{
}

} // verus!
