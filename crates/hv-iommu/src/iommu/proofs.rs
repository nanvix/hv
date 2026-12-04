// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: the memory that hv's tables and domain give every unit, as the cache invariant needs
//! it.

use super::*;
use crate::cache::tables_ok;
use crate::context::proofs::lemma_context_entry_valid;
use crate::context::spec::{as_context, spec_context_entry};
use hv_hwspec::addr::{PhysAddr, frame_number};
use hv_hwspec::iotlb::accesses_frame;
use hv_hwspec::iotlb::proofs::same_second_stage;
use hv_hwspec::vtd::context_entry;

verus! {

impl<B: Bus, M: TableMem, A: FrameAlloc> Iommu<B, M, A> {
    /// When physical memory `pm` holds the tables and the domain, it holds tables like hv's for
    /// unit `i`, through which DMA reaches only frames in `allowed`, if they include the mapped
    /// ones. The unit's address widths are also what `cache::lemma_access` needs.
    pub proof fn lemma_memory(&self, pm: PhysMem, i: int, allowed: Set<nat>)
        requires
            self.wf(),
            0 <= i < self.units().len(),
            agrees(pm, self.tables_contents()),
            agrees(pm, self.domain_contents()),
            self.mapped() <= allowed,
        ensures
            tables_ok(pm, self.units()[i].spec_caps()@, self.spec_root(), allowed),
            12 <= self.units()[i].spec_caps().haw < 64,
            30 <= self.units()[i].spec_caps().mgaw,
    {
        let unit = self.units@[i];
        assert(unit.wf());
        unit.lemma_supported();
        let caps = unit.spec_caps()@;
        let rta = self.spec_root();
        let slptp = self.domain.spec_root();
        let haw = caps.haw;
        let limit = self.limit@;
        self.domain.lemma_root();
        assert(slptp & 0xfff == 0 && slptp >> haw == 0) by (bit_vector)
            requires
                slptp % 0x1000 == 0,
                slptp < limit,
                limit <= 1u64 << haw,
                haw <= 52,
        ;
        let ctx = as_context(spec_context_entry(slptp, ROOT_DID));
        lemma_context_entry_valid(caps, slptp, ROOT_DID);
        assert forall|s: u16| #[trigger] context_entry(pm, caps, rta, s) == Some(ctx) by {
            self.tables.lemma_requesters(pm, caps, self.limit@, s);
        }
        assert forall|s1: u16, s2: u16|
            #![trigger context_entry(pm, caps, rta, s1), context_entry(pm, caps, rta, s2)]
            context_entry(pm, caps, rta, s1) is Some && context_entry(
                pm,
                caps,
                rta,
                s2,
            ) is Some implies same_second_stage(
            context_entry(pm, caps, rta, s1)->0,
            context_entry(pm, caps, rta, s2)->0,
        ) by {
            assert(context_entry(pm, caps, rta, s1) == Some(ctx));
            assert(context_entry(pm, caps, rta, s2) == Some(ctx));
        }
        assert forall|req: DmaRequest, pa: PhysAddr| #[trigger]
            accesses_frame(dma_outcome(pm, caps, rta, req), pa) implies allowed.contains(
            frame_number(pa) as nat,
        ) by {
            self.lemma_dma(pm, i, req);
            let a = req.addr;
            assert(a >> 12u64 == a / 0x1000) by (bit_vector);
        }
    }
}

} // verus!
