// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv-hwspec's `amdvi` reads of hv's IOMMUs, and what their caches may hold. How hides and
//! reveals change the memory of the domain's tables: one write at a time.

use vstd::prelude::*;

use super::AmdVi;
use crate::amdvi::cache::{cache_ok, tables_ok};
use crate::amdvi::mmio::Bus;
use crate::amdvi::start::Unit;
use hv_hwspec::addr::PhysMem;
use hv_hwspec::amdvi::AmdViRegs;
use hv_hwspec::amdvi::cache::AmdViCache;
use hv_hwspec::bits::bit;
use hv_paging::mem::{FrameAlloc, TableMem};

verus! {

/// Whether `regs` are what hv-hwspec's `amdvi` reads of IOMMU `u`'s registers: the device table
/// base register that hv wrote; the exclusion range's base and limit, which read 0 once hv has
/// cleared them; the host translation levels that HATS reports; and GTEn, the control register's
/// bit 16, which the IOMMU sets only if hv does. hv doesn't constrain HtAtsResv, nor whether the
/// IOMMU takes the MSI window as memory, which no register reports (`ht_ats_resv` and
/// `msi_as_memory`), so either may hold: what hv proves of its IOMMUs holds for every value of
/// each.
pub open spec fn regs_of<B: Bus, M: TableMem>(u: Unit<B, M>, regs: AmdViRegs) -> bool {
    let hw = u.regs.hw();
    &&& hw.dev_tab == Some(regs.dev_tab)
    &&& hw.excl_clear ==> regs.excl_base == 0 && regs.excl_limit == 0
    &&& hw.features.hats_levels == Some(regs.hats_levels)
    &&& regs.gt_en ==> bit(hw.control, 16)
}

/// The registers that hv-hwspec's `amdvi` reads of IOMMU `u`, which hv brought up: those that hv
/// programs, as `regs_of` pins them, and those that it doesn't, HtAtsResv and whether the IOMMU
/// takes the MSI window as memory, as `free` has them.
pub open spec fn programmed<B: Bus, M: TableMem>(u: Unit<B, M>, free: AmdViRegs) -> AmdViRegs {
    AmdViRegs {
        dev_tab: u.regs.hw().dev_tab->0,
        excl_base: 0,
        excl_limit: 0,
        hats_levels: u.regs.hw().features.hats_levels->0,
        gt_en: false,
        ..free
    }
}

impl<B: Bus, M: TableMem, A: FrameAlloc> AmdVi<B, M, A> {
    /// The caches `cache` of an IOMMU with registers `regs`, which reads physical memory `pm`, hold
    /// only what hv allows (`cache::cache_ok`): DMA through them reaches only the frames that the
    /// domain maps and those hidden since the last drain (`lemma_dma_reach`).
    pub open spec fn dma_ok(&self, pm: PhysMem, regs: AmdViRegs, cache: AmdViCache) -> bool {
        cache_ok(pm, regs, cache, self.mapped() + self.stale())
    }

    /// The caches `cache` of an IOMMU with registers `regs`, which reads physical memory `pm`, hold
    /// only what hv allows for the frames in `allowed`, and `pm` holds tables like hv's, through
    /// which DMA reaches only those frames: what DMA may reach partway through a hide or a reveal.
    pub open spec fn dma_within(
        &self,
        pm: PhysMem,
        regs: AmdViRegs,
        cache: AmdViCache,
        allowed: Set<nat>,
    ) -> bool {
        cache_ok(pm, regs, cache, allowed) && tables_ok(pm, regs, allowed)
    }

    /// The frames of every table that the IOMMUs walk: `memory()` holds each at its address.
    pub open spec fn tables(&self) -> Set<nat> {
        Set::<nat>::range(0, 0x10_0000_0000_0000).filter(
            |f: nat| self.memory().contains_key((f * 0x1000) as u64),
        )
    }

    /// The frames that the domain's allocator handed out and that haven't come back: those of
    /// every table that the IOMMUs walk, among others.
    pub open(super) spec fn used(&self) -> Set<u64> {
        self.domain.used()
    }

    /// The memory of the device table, which hides and reveals keep.
    pub open(super) spec fn dev_tab_contents(&self) -> Map<u64, Seq<u64>> {
        self.dev_tab.contents()
    }

    /// What the memory of the domain's tables held after each change so far, in order.
    pub open(super) spec fn history(&self) -> Seq<Map<u64, Seq<u64>>> {
        self.domain.history()
    }

    /// What the memory of the domain's tables held before change `k` of `new`'s history, which
    /// follows this AMD-Vi's: the domain's tables before the first one.
    pub open(super) spec fn before(&self, new: &Self, k: int) -> Map<u64, Seq<u64>>
        recommends
            self.history().len() <= k < new.history().len(),
    {
        self.domain.before(&new.domain, k)
    }

    /// `new` is this AMD-Vi after hides and reveals (`kept_by`), whose writes to the domain's
    /// tables `Domain::written` accounts for one at a time.
    pub open(super) spec fn written(&self, new: &Self) -> bool {
        &&& self.kept_by(new)
        &&& self.domain.written(&new.domain)
    }
}

} // verus!
