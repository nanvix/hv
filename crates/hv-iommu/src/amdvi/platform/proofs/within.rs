// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: what an IOMMU's DMA may reach partway through a hide or a reveal, as VT-d's `Iommu` has
//! it. The memory after each of their writes (`AmdVi::memory_after`) holds the device table, and
//! the tables of a domain like this AMD-Vi's, which maps only frames that this AMD-Vi or the later
//! one maps. Each write keeps an IOMMU's caches holding only what hv allows within any frames that
//! include those (`AmdVi::lemma_write`), and so do fills, evictions, and writes that miss the
//! tables. Where memory holds the tables, `dma_ok` is `dma_within` over the mapped and stale frames
//! (`AmdVi::lemma_dma_within`), which hides and reveals keep (`AmdVi::lemma_within_kept`), and
//! which gives `dma_within` over any frames that include them (`AmdVi::lemma_within_widen`). DMA
//! that an IOMMU admits there is to an allowed frame, and the drain's invalidation drains it while
//! it's in flight (`AmdVi::lemma_admits_covered`).

use vstd::prelude::*;

use super::lemma_like_refl;
use crate::amdvi::cache::cache_ok;
use crate::amdvi::cache::proofs::{lemma_access, lemma_evict, lemma_fill, lemma_widen};
use crate::amdvi::dte::proofs::lemma_entry;
use crate::amdvi::dte::{self, DOMAIN};
use crate::amdvi::io_table::AmdIo;
use crate::amdvi::mmio::Bus;
use crate::amdvi::platform::AmdVi;
use crate::amdvi::platform::spec::regs_of;
use crate::amdvi::port::AmdViModel;
use crate::domain::Domain;
use hv_hwspec::addr::{PhysAddr, PhysMem, frame_number};
use hv_hwspec::amdvi::cache::proofs::{
    lemma_pretranslated_blocked, lemma_whole_domain, whole_domain,
};
use hv_hwspec::amdvi::cache::{
    AmdPendingDma, AmdViCache, DteCached, dma_may_access, dte_may_cache, dte_may_use, inv_drains,
    may_access_frame, may_walk,
};
use hv_hwspec::amdvi::{
    AmdDmaRequest, AmdViRegs, Dte, IoWalk, dte, dte_domain, outcome, outcome_with,
};
use hv_hwspec::iommu::IommuModel;
use hv_paging::mem::{FrameAlloc, TableMem};
use hv_paging::table::proofs::lemma_agrees_submap;
use hv_paging::table::spec::agrees;

verus! {

impl<B: Bus, M: TableMem, A: FrameAlloc> AmdVi<B, M, A> {
    /// The tables of `d`, a domain like this AMD-Vi's, lie apart from the device table: the
    /// domain's allocator handed out the device table's frames for something else (`wf`).
    proof fn lemma_apart(&self, d: Domain<AmdIo, M, A>)
        requires
            self.wf(),
            self.domain.like(&d),
        ensures
            self.dev_tab.contents().dom().disjoint(d.contents().dom()),
    {
        let base = self.dev_tab.spec_base();
        self.dev_tab.lemma_frames(self.domain.spec_root(), self.sysmgt@);
        assert forall|t: u64| #[trigger]
            self.dev_tab.contents().contains_key(t) implies !d.contents().contains_key(t) by {
            let k = choose|k: int|
                0 <= k < dte::FRAMES as int && t == #[trigger] dte::spec::frame(base, k);
            assert(self.domain.others().contains(dte::spec::frame(base, k)));
        }
    }

    /// The memory before the first of the writes that took this AMD-Vi's tables to `new`'s holds
    /// this AMD-Vi's tables, and the memory after the last holds `new`'s.
    pub proof fn lemma_written_ends(&self, new: &Self)
        requires
            self.wf(),
            new.wf(),
            self.written(new),
        ensures
            self.memory_after(new, 0) == self.memory(),
            self.memory_after(new, self.writes(new)) == new.memory(),
    {
        self.domain.lemma_written_ends(&new.domain);
        self.lemma_apart(self.domain);
        new.lemma_apart(new.domain);
        assert(self.memory_after(new, 0) =~= self.memory());
        assert(self.memory_after(new, self.writes(new)) =~= new.memory());
    }

    /// Physical memory `pm` that holds the tables after `j` of the writes that took this AMD-Vi's
    /// tables to `new`'s holds the tables of this AMD-Vi with `d` for its domain, a domain like
    /// this AMD-Vi's whose tables that memory holds.
    proof fn lemma_agrees_after(&self, new: &Self, j: nat, pm: PhysMem, d: Domain<AmdIo, M, A>)
        requires
            self.wf(),
            self.domain.like(&d),
            d.contents().submap_of(self.domain.after(&new.domain, j)),
            agrees(pm, self.memory_after(new, j)),
        ensures
            agrees(pm, self.dev_tab.contents().union_prefer_right(d.contents())),
    {
        let m = self.memory_after(new, j);
        self.lemma_apart(d);
        assert forall|t: u64| #[trigger] d.contents().contains_key(t) implies m.contains_key(t)
            && m[t] == d.contents()[t] by {
            assert(d.contents().dom().contains(t));
            assert(!self.dev_tab.contents().dom().contains(t));
            assert(self.domain.after(&new.domain, j).contains_key(t));
        }
        lemma_agrees_submap(pm, m, self.dev_tab.contents());
        lemma_agrees_submap(pm, m, d.contents());
        lemma_agrees_union(pm, self.dev_tab.contents(), d.contents());
    }

    /// Each write of hides and reveals keeps IOMMU `i`'s caches holding only what hv allows, if
    /// the allowed frames include those that this AMD-Vi or `new`, this AMD-Vi after them, maps.
    /// Write `j` of those that took this AMD-Vi's tables to `new`'s took memory `pm`, which holds
    /// the tables after the first `j`, to memory `pn`, which holds them after `j + 1`: caches
    /// that held only what hv allows, for registers `regs`, in `pm` do so in `pn`, which holds
    /// tables like hv's, through which DMA reaches only allowed frames. A reveal's write turns
    /// present a leaf that the caches may hold as the entry at which a walk faulted, which grants
    /// nothing and leads no walk further (`lemma_pde_kept`).
    pub proof fn lemma_write(
        &self,
        new: &Self,
        j: nat,
        i: int,
        pm: PhysMem,
        pn: PhysMem,
        regs: AmdViRegs,
        cache: AmdViCache,
        allowed: Set<nat>,
    )
        requires
            self.wf(),
            self.written(new),
            j < self.writes(new),
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            agrees(pm, self.memory_after(new, j)),
            agrees(pn, self.memory_after(new, j + 1)),
            self.mapped() + new.mapped() <= allowed,
            cache_ok(pm, regs, cache, allowed),
        ensures
            self.dma_within(pn, regs, cache, allowed),
    {
        let k = (self.history().len() + j) as int;
        assert(self.domain.written_at(&new.domain, k));
        let (d, e) = choose|d: Domain<AmdIo, M, A>, e: Domain<AmdIo, M, A>| #[trigger]
            self.domain.write_by(&new.domain, k, d, e);
        self.lemma_agrees_after(new, j, pm, d);
        self.lemma_agrees_after(new, j + 1, pn, e);
        // `wf` asks that the stale frames be hidden ones, and `d` may not hide them; `cache_ok`
        // takes the allowed frames as a parameter, so emptying the stale ones drops nothing.
        let before = AmdVi { domain: d, stale: Ghost(Set::empty()), ..*self };
        let after = AmdVi { domain: e, ..before };
        lemma_like_refl(self.units@);
        before.lemma_cache_kept(&after, i, pm, pn, regs, cache, allowed);
        after.lemma_memory(pn, i, regs, allowed);
    }

    /// Writes that miss the tables partway through a hide or a reveal keep IOMMU `i`'s caches
    /// holding only what hv allows, as `lemma_write` has it: physical memories `pm` and `pn` both
    /// hold the tables after `j` of the writes that took this AMD-Vi's tables to `new`'s.
    pub proof fn lemma_within_framed(
        &self,
        new: &Self,
        j: nat,
        i: int,
        pm: PhysMem,
        pn: PhysMem,
        regs: AmdViRegs,
        cache: AmdViCache,
        allowed: Set<nat>,
    )
        requires
            self.wf(),
            self.written(new),
            j <= self.writes(new),
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            agrees(pm, self.memory_after(new, j)),
            agrees(pn, self.memory_after(new, j)),
            self.mapped() + new.mapped() <= allowed,
            self.dma_within(pm, regs, cache, allowed),
        ensures
            self.dma_within(pn, regs, cache, allowed),
    {
        let d = self.domain.lemma_after(&new.domain, j);
        self.lemma_agrees_after(new, j, pm, d);
        self.lemma_agrees_after(new, j, pn, d);
        let at = AmdVi { domain: d, stale: Ghost(Set::empty()), ..*self };
        at.lemma_kept_by_refl();
        at.lemma_cache_kept(&at, i, pm, pn, regs, cache, allowed);
        at.lemma_memory(pn, i, regs, allowed);
    }

    /// A fill from physical memory `pm` keeps an IOMMU's caches holding only what hv allows within
    /// frames `allowed`, for registers `regs`, if `pm` holds tables like hv's, through which DMA
    /// reaches only those frames: partway through a hide or a reveal, for one.
    pub proof fn lemma_within_fill(
        &self,
        pm: PhysMem,
        regs: AmdViRegs,
        pre: AmdViCache,
        post: AmdViCache,
        allowed: Set<nat>,
    )
        requires
            self.dma_within(pm, regs, pre, allowed),
            AmdViModel::fill(pm, regs, pre, post),
        ensures
            self.dma_within(pm, regs, post, allowed),
    {
        lemma_fill(pm, regs, pre, post, allowed);
    }

    /// Evictions keep an IOMMU's caches holding only what hv allows within frames `allowed`.
    pub proof fn lemma_within_evict(
        &self,
        pm: PhysMem,
        regs: AmdViRegs,
        pre: AmdViCache,
        post: AmdViCache,
        allowed: Set<nat>,
    )
        requires
            self.dma_within(pm, regs, pre, allowed),
            AmdViModel::evicts(pre, post),
        ensures
            self.dma_within(pm, regs, post, allowed),
    {
        lemma_evict(pm, regs, pre, post, allowed);
    }

    /// DMA that an IOMMU with registers `regs` admits through caches that hold only what hv allows
    /// within frames `allowed`, from physical memory `pm`, which holds tables like hv's, reaches
    /// only those frames.
    pub proof fn lemma_within_reach(
        &self,
        pm: PhysMem,
        regs: AmdViRegs,
        cache: AmdViCache,
        allowed: Set<nat>,
        pa: PhysAddr,
    )
        requires
            self.dma_within(pm, regs, cache, allowed),
            AmdViModel::dma_reaches(pm, regs, cache, pa),
        ensures
            allowed.contains(frame_number(pa) as nat),
    {
        let (req, domain) = choose|req: AmdDmaRequest, domain: u64|
            dma_may_access(pm, regs, cache, req, domain, pa);
        lemma_access(pm, regs, cache, allowed, req, domain, pa);
    }

    /// DMA that IOMMU `i`, with registers `regs`, admits partway through a hide or a reveal, and
    /// that may still be in flight (`p`), is to a frame in `allowed`, and the drain's
    /// INVALIDATE_IOMMU_PAGES of the whole of `DOMAIN` drains it: the IOMMU's caches hold only what
    /// hv allows within those frames, and physical memory `pm` holds the tables after `j` of the
    /// writes that took this AMD-Vi's tables to `new`'s. The device table, which those writes keep,
    /// gives every device a valid entry with DomainID `DOMAIN` that sets neither I nor a bit outside
    /// the model, so the request has that DomainID, and it isn't pretranslated, since the IOMMU
    /// blocks such requests (hv-hwspec's `lemma_pretranslated_blocked`).
    pub proof fn lemma_admits_covered(
        &self,
        new: &Self,
        j: nat,
        i: int,
        pm: PhysMem,
        regs: AmdViRegs,
        cache: AmdViCache,
        allowed: Set<nat>,
        p: AmdPendingDma,
    )
        requires
            self.wf(),
            self.written(new),
            j <= self.writes(new),
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            agrees(pm, self.memory_after(new, j)),
            self.dma_within(pm, regs, cache, allowed),
            AmdViModel::admits(pm, regs, cache, p),
        ensures
            AmdViModel::drain_covers(regs, p),
            allowed.contains(AmdViModel::pending_frame(p)),
    {
        let req = p.req;
        let pa = choose|pa: PhysAddr|
            frame_number(pa) == p.frame && #[trigger] dma_may_access(
                pm,
                regs,
                cache,
                req,
                p.domain,
                pa,
            );
        lemma_access(pm, regs, cache, allowed, req, p.domain, pa);
        let d = self.domain.lemma_after(&new.domain, j);
        self.lemma_agrees_after(new, j, pm, d);
        let at = AmdVi { domain: d, stale: Ghost(Set::empty()), ..*self };
        at.lemma_dtes(pm, i, regs);
        let s = self.sysmgt@[req.device_id as int] as u64;
        let e = dte::spec::entry(d.spec_root(), s);
        lemma_entry(d.spec_root(), s);
        assert(dte(pm, regs, req.device_id) == Some(e));
        let (x, w) = choose|x: Dte, w: IoWalk| #[trigger]
            dte_may_use(pm, regs, cache, req.device_id, x) && #[trigger] may_walk(
                pm,
                regs,
                cache,
                x,
                req.addr,
                w,
            ) && p.domain == dte_domain(x) && may_access_frame(outcome_with(regs, x, req, w), pa);
        if cache.dtes.contains(DteCached { device_id: req.device_id, dte: x }) {
            assert(dte_may_cache(pm, regs, DteCached { device_id: req.device_id, dte: x }));
        }
        if req.pretranslated {
            lemma_pretranslated_blocked(pm, regs, cache, req, p.domain, pa);
        }
        lemma_whole_domain(DOMAIN as u64, arbitrary(), arbitrary(), p);
    }

    /// Where physical memory `pm` holds the tables, IOMMU `i`'s caches hold only what hv allows,
    /// for registers `regs` (`dma_ok`), just when they do so within the mapped and stale frames
    /// (`dma_within`).
    pub proof fn lemma_dma_within(&self, pm: PhysMem, i: int, regs: AmdViRegs, cache: AmdViCache)
        requires
            self.wf(),
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            agrees(pm, self.memory()),
        ensures
            self.dma_ok(pm, regs, cache) <==> self.dma_within(
                pm,
                regs,
                cache,
                self.mapped() + self.stale(),
            ),
    {
        self.lemma_memory(pm, i, regs, self.mapped() + self.stale());
    }

    /// Caches that hold only what hv allows within frames `allowed` do so within any frames that
    /// include them, from memory that holds tables through which DMA reaches only those.
    pub proof fn lemma_within_widen(
        &self,
        pm: PhysMem,
        regs: AmdViRegs,
        cache: AmdViCache,
        allowed: Set<nat>,
        wider: Set<nat>,
    )
        requires
            self.dma_within(pm, regs, cache, allowed),
            allowed <= wider,
        ensures
            self.dma_within(pm, regs, cache, wider),
    {
        lemma_widen(pm, regs, cache, allowed, wider);
        assert forall|req: AmdDmaRequest, pa: PhysAddr| #[trigger]
            may_access_frame(outcome(pm, regs, req), pa) implies wider.contains(
            frame_number(pa) as nat,
        ) by {
            assert(allowed.contains(frame_number(pa) as nat));
        }
    }

    /// What an IOMMU's caches hold within any frames is the same for `new`, this AMD-Vi after
    /// hides, reveals, drains, and fault reads: `dma_within` reads only the registers, which
    /// `kept_by` keeps.
    pub proof fn lemma_within_kept(
        &self,
        new: &Self,
        pm: PhysMem,
        regs: AmdViRegs,
        cache: AmdViCache,
        allowed: Set<nat>,
    )
        requires
            self.kept_by(new),
        ensures
            new.dma_within(pm, regs, cache, allowed) == self.dma_within(pm, regs, cache, allowed),
    {
    }
}

/// Physical memory that holds the frames of `a` and those of `b`, with their entries, holds those
/// of their union.
proof fn lemma_agrees_union(pm: PhysMem, a: Map<u64, Seq<u64>>, b: Map<u64, Seq<u64>>)
    requires
        agrees(pm, a),
        agrees(pm, b),
    ensures
        agrees(pm, a.union_prefer_right(b)),
{
    let u = a.union_prefer_right(b);
    assert forall|t: u64, i: u64|
        #![trigger u[t][i as int]]
        u.contains_key(t) && i < 512 implies pm(t | (i << 3)) == u[t][i as int] by {
        if b.contains_key(t) {
            assert(u[t][i as int] == b[t][i as int]);
        } else {
            assert(u[t][i as int] == a[t][i as int]);
        }
    }
}

} // verus!
