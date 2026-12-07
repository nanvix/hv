// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the caches of an AMD IOMMU that translates through hv's device table may hold, as
//! hv-hwspec's `amdvi::cache` models them, and what DMA through them reaches: VT-d's `cache`, for
//! AMD-Vi.
//!
//! The invariant, `cache_ok`, holds at every point while hv runs:
//! - Each cached device table entry is the one in memory: hv never changes the device table once
//!   an IOMMU is on.
//! - Each page directory entry cached under the root's DomainID, `dte::DOMAIN`, is one that the
//!   IOMMU may cache from memory, which in tables like hv's, where no walk is left open, is one
//!   that a walk reaches or faults at; or it grants nothing and leads no walk further
//!   (`pde_harmless`): hv changes no entry that references a table, and a leaf that a reveal turns
//!   present may stay cached as the entry at which a walk faulted (§2.1.3).
//! - Each translation cached under `DOMAIN` came from a memory with the same device table entries,
//!   since the DomainID tags it rather than the device, and tables like hv's, through which DMA
//!   reached only allowed frames.
//!
//! Every valid entry of hv's device table names `DOMAIN`, so no request uses the entries cached
//! under other DomainIDs. Between two drains, the allowed frames are those that the identity domain
//! maps, plus those hidden since the last drain: a drain leaves nothing cached under `DOMAIN`
//! (`whole_domain`, §2.4.3). `cache_ok` holds from an IOMMU's bring-up on, once its
//! INVALIDATE_IOMMU_ALL completes (`proofs::lemma_global`), through fills, evictions, and drains
//! (`proofs::lemma_fill`, `lemma_evict`, and `lemma_drain`), for wider allowed frames
//! (`proofs::lemma_widen`), and through hides and reveals (`AmdVi::lemma_cache_kept`) and each of
//! their writes (`AmdVi::lemma_write`).
//!
//! Through such caches, a request reaches only allowed frames (`proofs::lemma_access`), whether
//! the IOMMU takes the MSI window as interrupts or as memory, and whether HtAtsResv reserves the
//! address translation range (`AmdViRegs::msi_as_memory` and `ht_ats_resv`): tables like hv's
//! (`tables_ok`) give each request an allowed frame, a message, or a block, under either value of
//! each. That includes requests with a PASID TLP prefix, which the IOMMU blocks, since hv keeps
//! guest translation off (GTEn) and every entry valid (hwspec's
//! `amdvi::proofs::lemma_pasid_blocked`).
//!
//! `AmdVi::dma_ok` states the invariant for each of hv's IOMMUs, with whatever registers hv-hwspec
//! reads of it (`platform::spec::regs_of`), over the memory of every table that they walk
//! (`AmdVi::memory`), which holds tables like hv's (`AmdVi::lemma_memory`): through such caches,
//! DMA reaches only the frames that the domain maps and those hidden since the last drain
//! (`AmdVi::lemma_dma_reach`), and writes that miss those tables keep the invariant
//! (`AmdVi::lemma_dma_framed`). So do fills, evictions, drains, hides, and reveals
//! (`AmdVi::lemma_dma_fill`, `lemma_dma_evict`, `lemma_dma_drain`, and `lemma_dma_kept`), and calls
//! that allow every frame allowed before (`AmdVi::lemma_dma_same`). It holds from an IOMMU's
//! bring-up on (`AmdVi::lemma_dma_global`).

use crate::amdvi::dte::DOMAIN;
use hv_hwspec::addr::{PhysAddr, PhysMem, frame_number};
use hv_hwspec::amdvi::cache::proofs::{
    amdvi_domains_consistent, domain_modeled, domain_tables_ok, no_cache, pde_harmless,
};
use hv_hwspec::amdvi::cache::{
    AmdViCache, DteCached, PdeCached, TranslationCached, dte_may_cache, may_access_frame,
    pde_may_cache, translation_may_cache,
};
use hv_hwspec::amdvi::{AmdDmaRequest, AmdViRegs, dte, dte_domain, dte_v, outcome};
use vstd::prelude::*;

pub mod proofs;

verus! {

/// Whether every request to an IOMMU with registers `regs`, which reads its tables from physical
/// memory `pm` and caches nothing, may access only frames in `allowed`, with a PASID TLP prefix or
/// without: the IOMMU takes it as a message, blocks it, or lets it access an allowed frame, and
/// leaves no request's outcome open.
pub open spec fn confined(pm: PhysMem, regs: AmdViRegs, allowed: Set<nat>) -> bool {
    forall|req: AmdDmaRequest, pa: PhysAddr| #[trigger]
        may_access_frame(outcome(pm, regs, req), pa) ==> allowed.contains(frame_number(pa) as nat)
}

/// Whether physical memories `pm` and `pn` hold the same device table entry for every DeviceID,
/// the table being where `regs` say.
pub open spec fn same_dtes(pm: PhysMem, pn: PhysMem, regs: AmdViRegs) -> bool {
    forall|i: u16|
        #![trigger dte(pm, regs, i)]
        #![trigger dte(pn, regs, i)]
        dte(pm, regs, i) == dte(pn, regs, i)
}

/// Whether physical memory `pm` holds tables like hv's for an IOMMU with registers `regs`: every
/// valid device table entry has the root's DomainID, `DOMAIN`; those entries translate alike and
/// set no bit outside the model, and those that translate through page tables walk well-formed
/// tables whose entries that aren't present are inert; and DMA with nothing cached reaches only
/// frames in `allowed` (`confined`).
pub open spec fn tables_ok(pm: PhysMem, regs: AmdViRegs, allowed: Set<nat>) -> bool {
    &&& forall|i: u16|
        #![trigger dte(pm, regs, i)]
        dte(pm, regs, i) is Some && dte_v(dte(pm, regs, i)->0) ==> dte_domain(dte(pm, regs, i)->0)
            == DOMAIN as u64
    &&& amdvi_domains_consistent(pm, regs)
    &&& domain_modeled(pm, regs, DOMAIN as u64)
    &&& domain_tables_ok(pm, regs, DOMAIN as u64)
    &&& confined(pm, regs, allowed)
}

/// Whether the IOMMU may hold translation `e` for hv, when it reads physical memory `pm`: it may
/// have been cached, with nothing else cached, from a memory that held `pm`'s device table entries
/// and tables like hv's, through which DMA reached only frames in `allowed`.
pub open spec fn translation_ok(
    pm: PhysMem,
    regs: AmdViRegs,
    e: TranslationCached,
    allowed: Set<nat>,
) -> bool {
    exists|m: PhysMem| #[trigger]
        translation_may_cache(m, regs, no_cache(), e) && same_dtes(m, pm, regs) && tables_ok(
            m,
            regs,
            allowed,
        )
}

/// Whether the caches `cache` of an IOMMU with registers `regs`, which reads physical memory `pm`,
/// hold only what hv allows:
/// - device table entries that are in memory;
/// - under `DOMAIN`, page directory entries that it may cache with nothing else cached
///   (`pde_may_cache`), and harmless ones (`pde_harmless`);
/// - under `DOMAIN`, translations that `translation_ok` allows for the frames in `allowed`.
pub open spec fn cache_ok(
    pm: PhysMem,
    regs: AmdViRegs,
    cache: AmdViCache,
    allowed: Set<nat>,
) -> bool {
    &&& forall|c: DteCached| #[trigger] cache.dtes.contains(c) ==> dte_may_cache(pm, regs, c)
    &&& forall|c: PdeCached| #[trigger]
        cache.pdes.contains(c) && c.domain == DOMAIN as u64 ==> pde_may_cache(
            pm,
            regs,
            no_cache(),
            c,
        ) || pde_harmless(c)
    &&& forall|e: TranslationCached| #[trigger]
        cache.translations.contains(e) && e.domain == DOMAIN as u64 ==> translation_ok(
            pm,
            regs,
            e,
            allowed,
        )
}

} // verus!
