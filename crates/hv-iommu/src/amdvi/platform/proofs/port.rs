// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: what hv-partition's `Iommu` port reads of AMD-Vi, as VT-d's `Iommu` has it. The memory
//! of the tables that the IOMMUs walk holds exactly their frames (`AmdVi::lemma_tables`). What
//! keeps `dma_ok`, for IOMMU `i` and every register value that hv-hwspec's `amdvi` may read of it
//! (`regs_of`): writes that miss the tables, fills, evictions, the bring-up's
//! INVALIDATE_IOMMU_ALL, the drain's INVALIDATE_IOMMU_PAGES, hides and reveals, and calls that
//! allow every frame allowed before.

use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_multiples_vanish};
use vstd::prelude::*;

use crate::amdvi::cache::proofs::{
    lemma_drain, lemma_evict, lemma_fill, lemma_global, lemma_widen,
};
use crate::amdvi::dte::{self, DOMAIN};
use crate::amdvi::mmio::Bus;
use crate::amdvi::platform::AmdVi;
use crate::amdvi::platform::spec::regs_of;
use hv_hwspec::addr::PhysMem;
use hv_hwspec::amdvi::AmdViRegs;
use hv_hwspec::amdvi::cache::proofs::whole_domain;
use hv_hwspec::amdvi::cache::{
    AmdViCache, AmdViInvalidation, amdvi_evicts, amdvi_fill, amdvi_invalidate,
};
use hv_paging::mem::{FrameAlloc, TableMem};
use hv_paging::table::spec::agrees;

verus! {

impl<B: Bus, M: TableMem, A: FrameAlloc> AmdVi<B, M, A> {
    /// `memory()` holds, at 4-KByte-aligned addresses, exactly the frames of the tables that the
    /// IOMMUs walk, which the domain's allocator handed out: the device table's, which it handed
    /// out for something other than the domain's tables (`wf`), and the domain's. Unlike VT-d's,
    /// it leaves out that those two sets of frames are disjoint, which hv-partition's `Iommu` port
    /// doesn't read.
    pub proof fn lemma_tables(&self)
        requires
            self.wf(),
        ensures
            forall|a: u64| #[trigger]
                self.memory().contains_key(a) <==> a % 4096 == 0 && self.tables().contains(
                    (a / 4096) as nat,
                ),
            self.memory().dom() <= self.used(),
    {
        let base = self.dev_tab.spec_base();
        self.dev_tab.lemma_frames(self.domain.spec_root(), self.sysmgt@);
        self.domain.lemma_frames();
        assert(base % 4096 == 0) by (bit_vector)
            requires
                base & 0xfff == 0,
        ;
        assert forall|a: u64| #[trigger] self.memory().contains_key(a) implies a % 4096 == 0
            && self.used().contains(a) by {
            if !self.domain.contents().contains_key(a) {
                let k = choose|k: int|
                    0 <= k < dte::FRAMES as int && a == #[trigger] dte::spec::frame(base, k);
                assert(self.domain.others().contains(dte::spec::frame(base, k)));
                lemma_mod_multiples_vanish(k, base as int, 4096);
            }
        }
        assert forall|a: u64| #[trigger]
            self.memory().contains_key(a) <==> a % 4096 == 0 && self.tables().contains(
                (a / 4096) as nat,
            ) by {
            let f = (a / 4096) as nat;
            lemma_fundamental_div_mod(a as int, 4096);
            assert(a / 4096 < 0x10_0000_0000_0000u64) by (bit_vector);
            if a % 4096 == 0 {
                assert((f * 0x1000) as u64 == a);
            }
        }
    }

    /// IOMMU `i`'s caches that hold only what hv allows, for registers `regs`, in physical memory
    /// `pm` do so in memory `pn` too, if both hold the tables: writes that miss the tables keep
    /// `dma_ok`.
    pub proof fn lemma_dma_framed(
        &self,
        pm: PhysMem,
        pn: PhysMem,
        i: int,
        regs: AmdViRegs,
        cache: AmdViCache,
    )
        requires
            self.wf(),
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            agrees(pm, self.memory()),
            agrees(pn, self.memory()),
            self.dma_ok(pm, regs, cache),
        ensures
            self.dma_ok(pn, regs, cache),
    {
        self.lemma_kept_by_refl();
        self.lemma_cache_kept(self, i, pm, pn, regs, cache, self.mapped() + self.stale());
    }

    /// A fill keeps IOMMU `i`'s caches holding only what hv allows, for registers `regs`, when
    /// physical memory `pm` holds the tables.
    pub proof fn lemma_dma_fill(
        &self,
        pm: PhysMem,
        i: int,
        regs: AmdViRegs,
        pre: AmdViCache,
        post: AmdViCache,
    )
        requires
            self.wf(),
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            agrees(pm, self.memory()),
            self.dma_ok(pm, regs, pre),
            amdvi_fill(pm, regs, pre, post),
        ensures
            self.dma_ok(pm, regs, post),
    {
        let allowed = self.mapped() + self.stale();
        self.lemma_memory(pm, i, regs, allowed);
        lemma_fill(pm, regs, pre, post, allowed);
    }

    /// Evictions keep IOMMU `i`'s caches holding only what hv allows, for any registers `regs`:
    /// like hv-partition's port, this lemma needs no `wf`, so no `regs_of` either.
    pub proof fn lemma_dma_evict(
        &self,
        pm: PhysMem,
        i: int,
        regs: AmdViRegs,
        pre: AmdViCache,
        post: AmdViCache,
    )
        requires
            0 <= i < self.units().len(),
            self.dma_ok(pm, regs, pre),
            amdvi_evicts(pre, post),
        ensures
            self.dma_ok(pm, regs, post),
    {
        lemma_evict(pm, regs, pre, post, self.mapped() + self.stale());
    }

    /// Once IOMMU `i` completes INVALIDATE_IOMMU_ALL, its caches hold nothing, so they hold only
    /// what hv allows, for registers `regs`, in any physical memory `pm`: the end of its bring-up,
    /// whose first commands are INVALIDATE_IOMMU_ALL and a COMPLETION_WAIT (`up`). Unlike VT-d's
    /// global IOTLB invalidation, it empties the cache of device table entries too, so what the
    /// IOMMU cached before doesn't matter.
    pub proof fn lemma_dma_global(
        &self,
        pm: PhysMem,
        i: int,
        regs: AmdViRegs,
        pre: AmdViCache,
        post: AmdViCache,
    )
        requires
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            amdvi_invalidate(pre, post, AmdViInvalidation::All),
        ensures
            self.dma_ok(pm, regs, post),
    {
        lemma_global(pm, regs, pre, post, self.mapped() + self.stale());
    }

    /// Once IOMMU `i` completes the drain's INVALIDATE_IOMMU_PAGES for all of `DOMAIN`, its caches
    /// hold no page directory entry or translation under `DOMAIN`. They then hold only what hv
    /// allows, for registers `regs`, for `new`, whatever frames it maps and hides: this AMD-Vi
    /// after the drain, whose stale frames are none, for one (`lemma_regs_kept` gives `new`'s
    /// IOMMU `i` the same registers).
    pub proof fn lemma_dma_drain(
        &self,
        new: &Self,
        pm: PhysMem,
        i: int,
        regs: AmdViRegs,
        pre: AmdViCache,
        post: AmdViCache,
    )
        requires
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            self.dma_ok(pm, regs, pre),
            amdvi_invalidate(pre, post, whole_domain(DOMAIN as u64)),
        ensures
            new.dma_ok(pm, regs, post),
    {
        lemma_drain(pm, regs, pre, post, self.mapped() + self.stale(), new.mapped() + new.stale());
    }

    /// Hides and reveals keep IOMMU `i`'s caches holding only what hv allows: when `new` is this
    /// AMD-Vi after them, caches that did so for this AMD-Vi, for registers `regs`, in physical
    /// memory `pm`, which holds its tables, do so for `new` in memory `pn`, which holds `new`'s, if
    /// `new` allows every frame that this AMD-Vi allows. A hide moves its frame from the mapped
    /// frames to the stale ones, and a reveal maps its frame again.
    pub proof fn lemma_dma_kept(
        &self,
        new: &Self,
        i: int,
        pm: PhysMem,
        pn: PhysMem,
        regs: AmdViRegs,
        cache: AmdViCache,
    )
        requires
            self.wf(),
            new.wf(),
            self.kept_by(new),
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            agrees(pm, self.memory()),
            agrees(pn, new.memory()),
            self.dma_ok(pm, regs, cache),
            self.mapped() + self.stale() <= new.mapped() + new.stale(),
        ensures
            new.dma_ok(pn, regs, cache),
    {
        let allowed = self.mapped() + self.stale();
        self.lemma_cache_kept(new, i, pm, pn, regs, cache, allowed);
        lemma_widen(pn, regs, cache, allowed, new.mapped() + new.stale());
    }

    /// Calls that allow every frame that this AMD-Vi allows keep IOMMU `i`'s caches holding only
    /// what hv allows, for registers `regs`, in the same physical memory `pm`: `dma_ok` reads
    /// nothing else of the AMD-Vi.
    pub proof fn lemma_dma_same(
        &self,
        new: &Self,
        i: int,
        pm: PhysMem,
        regs: AmdViRegs,
        cache: AmdViCache,
    )
        requires
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            self.dma_ok(pm, regs, cache),
            self.mapped() + self.stale() <= new.mapped() + new.stale(),
        ensures
            new.dma_ok(pm, regs, cache),
    {
        lemma_widen(pm, regs, cache, self.mapped() + self.stale(), new.mapped() + new.stale());
    }
}

} // verus!
