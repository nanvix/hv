// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about DMA translation by an AMD IOMMU: a device whose entry is invalid reaches every
//! address untranslated, so each device's entry must be valid; with the exclusion range off, a
//! valid entry without I, and translation on, a request reaches only what the page tables map for
//! it; and with the exclusion range off, a request with a PASID TLP prefix from a device whose
//! entry leaves guest translation off, as every entry within the model does, reaches nothing.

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
/// request with a PASID reaches no address either.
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

/// With the exclusion range off, a request with a PASID TLP prefix is blocked, whatever its
/// address, from a device beyond the device table, and from one whose entry is valid but doesn't
/// turn guest translation on (TV and GV): guest translation isn't active for the device, so the
/// prefix makes the request invalid (§2.5.9, Tables 5 and 64).
pub proof fn lemma_pasid_blocked(mem: PhysMem, regs: AmdViRegs, req: AmdDmaRequest)
    requires
        req.pasid,
        !bit(regs.excl_base, 0),
        dte(mem, regs, req.device_id) matches Some(d) ==> dte_v(d) && !(dte_tv(d) && dte_gv(d)),
    ensures
        outcome(mem, regs, req) == Some(AmdDmaOutcome::Blocked),
{
}

/// GV is among the fields that `dte_unmodeled` leaves out, so an entry within the model leaves
/// guest translation off.
pub proof fn lemma_modeled_guest_off(d: Dte)
    requires
        !dte_unmodeled(d),
    ensures
        !dte_gv(d),
{
    let (lo, low, gcr3, top) = (d.lo, mask(8, 2), mask(60, 52), mask(63, 63));
    assert(gcr3 == (u64::MAX >> 3u64) & (u64::MAX << 52u64));
    assert(lo & (1u64 << 55u64) == 0) by (bit_vector)
        requires
            lo & (low | gcr3 | top) == 0,
            gcr3 == (u64::MAX >> 3u64) & (u64::MAX << 52u64),
    ;
}

} // verus!
