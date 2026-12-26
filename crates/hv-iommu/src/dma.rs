// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What DMA does through a unit that translates with hv's root and context tables, which send
//! every requester to the root's identity domain, as hv-hwspec's `dma_outcome` models a unit
//! that reads its tables from memory (§3.7, §3.9, §3.15; Table 30). A root device reaches exactly
//! the addresses of the frames that the domain maps, each at itself; requests with PASID,
//! translated requests, and every other address are blocked, and the interrupt range never
//! reaches memory.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::caps::AW_4_LEVEL;
#[cfg(verus_only)]
use crate::context::ROOT_DID;
#[cfg(verus_only)]
use crate::context::proofs::lemma_context_entry_valid;
#[cfg(verus_only)]
use crate::context::spec::{as_context, spec_context_entry};
#[cfg(verus_only)]
use crate::domain::Domain;
#[cfg(verus_only)]
use crate::second_stage::SecondStage;
#[cfg(verus_only)]
use crate::tables::Tables;
#[cfg(verus_only)]
use hv_hwspec::addr::PhysMem;
#[cfg(verus_only)]
use hv_hwspec::bits::bit;
#[cfg(verus_only)]
use hv_hwspec::iotlb::proofs::no_cache;
#[cfg(verus_only)]
use hv_hwspec::vtd::proofs::lemma_pasid_blocked;
#[cfg(verus_only)]
use hv_hwspec::vtd::{
    DmaOutcome, DmaRequest, VtdCaps, dma_outcome, in_interrupt_range, input_width,
};
#[cfg(verus_only)]
use hv_paging::mem::{FrameAlloc, TableMem};
#[cfg(verus_only)]
use hv_paging::table::spec::agrees;

verus! {

/// The width of the DMA addresses that a unit translates through 4-level tables: its MGAW, at
/// most 48 (§3.7).
pub open spec fn width(caps: VtdCaps) -> u64 {
    if caps.mgaw < 48 {
        caps.mgaw
    } else {
        48
    }
}

/// What request `req` does through the identity domain that maps the frames `mapped`, on a
/// unit that translates addresses below 2^`width`.
pub open spec fn outcome(mapped: Set<nat>, width: u64, req: DmaRequest) -> DmaOutcome {
    if req.pasid {
        DmaOutcome::Blocked
    } else if !req.translated && in_interrupt_range(req.addr) {
        DmaOutcome::InterruptRange
    } else if !req.translated && req.addr >> width == 0 && mapped.contains(
        req.addr as nat / 0x1000,
    ) {
        DmaOutcome::Access(req.addr)
    } else {
        DmaOutcome::Blocked
    }
}

/// A unit with capabilities `caps` that translates with `tables`, whose context entries
/// reference `domain`, reading both from physical memory `pm`, does with every request what
/// `outcome` says. The tables and the domain's pages must lie below `limit`, at most 2^HAW, and
/// the unit must support 4-level tables and the domain's page sizes. A request with PASID is
/// blocked, since the root table is in legacy mode (hwspec's `lemma_pasid_blocked`).
pub proof fn lemma_outcome<M: TableMem, N: TableMem, A: FrameAlloc>(
    pm: PhysMem,
    caps: VtdCaps,
    tables: &Tables<M>,
    limit: u64,
    domain: &Domain<SecondStage, N, A>,
    req: DmaRequest,
)
    requires
        tables.wf(limit),
        domain.wf(),
        tables.spec_slptp() == domain.spec_root(),
        agrees(pm, tables.contents()),
        agrees(pm, domain.contents()),
        12 <= caps.haw <= 52,
        limit <= 1u64 << caps.haw,
        domain.spec_max_phys() <= limit,
        bit(caps.sagaw, AW_4_LEVEL),
        domain.spec_max_leaf() >= 2 ==> caps.page_2m,
        domain.spec_max_leaf() >= 3 ==> caps.page_1g,
    ensures
        dma_outcome(pm, caps, tables.spec_root(), req) == outcome(
            domain.mapped(),
            width(caps),
            req,
        ),
{
    let slptp = domain.spec_root();
    domain.lemma_root();
    assert(slptp & 0xfff == 0) by (bit_vector)
        requires
            slptp % 0x1000 == 0,
    ;
    if req.pasid {
        lemma_pasid_blocked(pm, caps, tables.spec_root(), no_cache(), req, ROOT_DID, 0);
    } else if !(!req.translated && in_interrupt_range(req.addr)) {
        tables.lemma_requesters(pm, caps, limit, req.source_id);
        let haw = caps.haw;
        assert(slptp >> haw == 0) by (bit_vector)
            requires
                slptp < limit,
                limit <= 1u64 << haw,
                haw <= 52,
        ;
        lemma_context_entry_valid(caps, slptp, ROOT_DID);
        let ctx = as_context(spec_context_entry(slptp, ROOT_DID));
        assert(ctx.lo == slptp | 1);
        if !req.translated {
            let w = width(caps);
            assert(input_width(caps, ctx) == w);
            let addr = req.addr;
            if addr >> w == 0 {
                assert(addr < 0x1_0000_0000_0000u64) by (bit_vector)
                    requires
                        addr >> w == 0,
                        w <= 48,
                ;
                domain.lemma_hardware(pm, caps, addr);
            }
        }
    }
}

} // verus!
