// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas that evaluate the capability layout, and that legacy mode blocks requests with PASID.

use vstd::prelude::*;

use super::*;
use crate::iotlb::*;

verus! {

/// A request with PASID is blocked whatever its source-id, address, and context entry, and
/// accesses no memory whatever the unit caches (Table 30: RTA.2).
pub proof fn lemma_pasid_blocked(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    cache: VtdCache,
    req: DmaRequest,
    did: u64,
    pa: PhysAddr,
)
    requires
        req.pasid,
    ensures
        dma_outcome(mem, caps, rta, req) == DmaOutcome::Blocked,
        forall|ctx: ContextEntry, t: Option<SsTranslation>| #[trigger]
            dma_outcome_with(caps, ctx, req, t) == DmaOutcome::Blocked,
        !dma_may_access(mem, caps, rta, cache, req, did, pa),
{
}

/// The capabilities of QEMU's intel-iommu, from the registers that docs/nested-probe.md records:
/// VT-d 1.0 with read and write draining, so an IOTLB invalidation that sets DR and DW drains
/// every kind of request.
pub proof fn lemma_qemu_caps(haw_field: u8)
    ensures
        ({
            let caps = vtd_caps(haw_field, 0x10, 0x80d2_008c_222f_0606, 0xf42);
            &&& caps.major_version == 1 && caps.drd && caps.dwd
            &&& caps.mgaw == 48 && caps.sagaw == 6 && caps.nd == 6 && caps.mamv == 18
            &&& caps.page_2m && caps.page_1g && caps.psi
            &&& caps.pass_through && !caps.device_tlb && !caps.snoop_control
            &&& drains_all(caps, DrainHints { dr: true, dw: true })
        }),
{
    assert(bit(0x80d2_008c_222f_0606, 55) && bit(0x80d2_008c_222f_0606, 54)) by (compute);
    assert(bit(0x80d2_008c_222f_0606, 39) && bit(0x80d2_008c_222f_0606, 35)) by (compute);
    assert(bit(0x80d2_008c_222f_0606, 34)) by (compute);
    assert(bits(0x80d2_008c_222f_0606, 21, 16) == 47) by (compute);
    assert(bits(0x80d2_008c_222f_0606, 12, 8) == 6) by (compute);
    assert(bits(0x80d2_008c_222f_0606, 2, 0) == 6) by (compute);
    assert(bits(0x80d2_008c_222f_0606, 53, 48) == 18) by (compute);
    assert(bit(0xf42, 6) && !bit(0xf42, 2) && !bit(0xf42, 7)) by (compute);
    assert(bits(0x10, 7, 4) == 1) by (compute);
}

} // verus!
