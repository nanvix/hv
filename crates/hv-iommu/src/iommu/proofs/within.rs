// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: what a unit's DMA may reach partway through a hide or a reveal. The memory after each
//! of their writes (`Iommu::memory_after`) holds the root and context tables, and those of a domain
//! like this VT-d's, which maps only frames that this VT-d or the later one maps. Each write keeps
//! a unit's caches holding only what hv allows within any frames that include those
//! (`Iommu::lemma_write`), and so do fills, evictions, and writes that miss the tables. Where
//! memory holds the tables, `dma_ok` is `dma_within` over the mapped and stale frames
//! (`Iommu::lemma_dma_within`), which hides and reveals keep (`Iommu::lemma_within_kept`), and
//! which gives `dma_within` over any frames that include them (`Iommu::lemma_within_widen`).
//! DMA that a unit admits there is to an allowed frame, and the drain's invalidation drains it
//! while it's in flight (`Iommu::lemma_admits_covered`).

use super::*;
use crate::cache::lemma_in_memory;
use crate::descriptor::spec::drain_all;
use hv_hwspec::iotlb::{
    IotlbCached, IotlbInvalidation, PendingDma, iotlb_inv_drains, iotlb_usable_for,
    ss_may_translate,
};
use hv_hwspec::vtd::{SsTranslation, dma_outcome_with, outcome_through};

verus! {

impl<B: Bus, M: TableMem, A: FrameAlloc> Iommu<B, M, A> {
    /// The memory before the first of the writes that took this VT-d's tables to `new`'s holds
    /// this VT-d's tables, and the memory after the last holds `new`'s.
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
        self.lemma_tables();
        new.lemma_tables();
        assert(self.memory_after(new, 0) =~= self.memory());
        assert(self.memory_after(new, self.writes(new)) =~= new.memory());
    }

    /// Physical memory `pm` that holds the tables after `j` of the writes that took this VT-d's
    /// tables to `new`'s holds the root and context tables, and those of `d`, a domain like this
    /// VT-d's whose tables that memory holds: the domain's allocator handed out the root and
    /// context tables' frames for other uses.
    proof fn lemma_agrees_after(
        &self,
        new: &Self,
        j: nat,
        pm: PhysMem,
        d: Domain<SecondStage, M, A>,
    )
        requires
            self.wf(),
            self.domain.like(&d),
            d.contents().submap_of(self.domain.after(&new.domain, j)),
            agrees(pm, self.memory_after(new, j)),
        ensures
            agrees(pm, self.tables_contents()),
            agrees(pm, d.contents()),
    {
        let m = self.memory_after(new, j);
        self.tables.lemma_frames(self.limit@);
        assert forall|a: u64| #[trigger] d.contents().contains_key(a) implies m.contains_key(a)
            && m[a] == d.contents()[a] by {
            assert(!self.tables.frames().contains(a));
        }
        lemma_agrees_submap(pm, m, self.tables_contents());
        lemma_agrees_submap(pm, m, d.contents());
    }

    /// Each write of hides and reveals keeps unit `i`'s caches holding only what hv allows, if
    /// the allowed frames include those that this VT-d or `new`, this VT-d after them, maps.
    /// Write `j` of those that took this VT-d's tables to `new`'s took memory `pm`, which holds
    /// the tables after the first `j`, to memory `pn`, which holds them after `j + 1`: caches that
    /// held only what hv allows in `pm` do so in `pn`, which holds tables like hv's, through which
    /// DMA reaches only allowed frames.
    pub proof fn lemma_write(
        &self,
        new: &Self,
        j: nat,
        i: int,
        pm: PhysMem,
        pn: PhysMem,
        cache: VtdCache,
        allowed: Set<nat>,
    )
        requires
            self.wf(),
            self.written(new),
            j < self.writes(new),
            0 <= i < self.units().len(),
            agrees(pm, self.memory_after(new, j)),
            agrees(pn, self.memory_after(new, j + 1)),
            self.mapped() + new.mapped() <= allowed,
            cache_ok(pm, self.units()[i].spec_caps()@, self.spec_root(), cache, allowed),
        ensures
            self.dma_within(pn, i, cache, allowed),
    {
        let k = (self.history().len() + j) as int;
        assert(self.domain.written_at(&new.domain, k));
        let (d, e) = choose|d: Domain<SecondStage, M, A>, e: Domain<SecondStage, M, A>| #[trigger]
            self.domain.write_by(&new.domain, k, d, e);
        self.lemma_agrees_after(new, j, pm, d);
        self.lemma_agrees_after(new, j + 1, pn, e);
        let before = Iommu { domain: d, stale: Ghost(Set::empty()), ..*self };
        let after = Iommu { domain: e, ..before };
        before.lemma_cache_kept(&after, i, pm, pn, cache, allowed);
        after.lemma_memory(pn, i, allowed);
    }

    /// Writes that miss the tables partway through a hide or a reveal keep unit `i`'s caches
    /// holding only what hv allows, as `lemma_write` has it: physical memories `pm` and `pn` both
    /// hold the tables after `j` of the writes that took this VT-d's tables to `new`'s.
    pub proof fn lemma_within_framed(
        &self,
        new: &Self,
        j: nat,
        i: int,
        pm: PhysMem,
        pn: PhysMem,
        cache: VtdCache,
        allowed: Set<nat>,
    )
        requires
            self.wf(),
            self.written(new),
            j <= self.writes(new),
            0 <= i < self.units().len(),
            agrees(pm, self.memory_after(new, j)),
            agrees(pn, self.memory_after(new, j)),
            self.mapped() + new.mapped() <= allowed,
            self.dma_within(pm, i, cache, allowed),
        ensures
            self.dma_within(pn, i, cache, allowed),
    {
        let d = self.domain.lemma_after(&new.domain, j);
        self.lemma_agrees_after(new, j, pm, d);
        self.lemma_agrees_after(new, j, pn, d);
        let at = Iommu { domain: d, stale: Ghost(Set::empty()), ..*self };
        at.lemma_kept_by_refl();
        at.lemma_cache_kept(&at, i, pm, pn, cache, allowed);
        at.lemma_memory(pn, i, allowed);
    }

    /// A fill from physical memory `pm` keeps unit `i`'s caches holding only what hv allows
    /// within frames `allowed`, if `pm` holds tables like hv's, through which DMA reaches only
    /// those frames: partway through a hide or a reveal, for one.
    pub proof fn lemma_within_fill(
        &self,
        pm: PhysMem,
        i: int,
        pre: VtdCache,
        post: VtdCache,
        allowed: Set<nat>,
    )
        requires
            self.dma_within(pm, i, pre, allowed),
            VtdModel::fill(pm, self.unit_caps(i), pre, post),
        ensures
            self.dma_within(pm, i, post, allowed),
    {
        lemma_fill(pm, self.units()[i].spec_caps()@, self.spec_root(), pre, post, allowed);
    }

    /// Evictions keep unit `i`'s caches holding only what hv allows within frames `allowed`.
    pub proof fn lemma_within_evict(
        &self,
        pm: PhysMem,
        i: int,
        pre: VtdCache,
        post: VtdCache,
        allowed: Set<nat>,
    )
        requires
            self.dma_within(pm, i, pre, allowed),
            VtdModel::evicts(pre, post),
        ensures
            self.dma_within(pm, i, post, allowed),
    {
        lemma_evict(pm, self.units()[i].spec_caps()@, self.spec_root(), pre, post, allowed);
    }

    /// DMA that unit `i` admits through caches that hold only what hv allows within frames
    /// `allowed`, from physical memory `pm`, which holds tables like hv's, reaches only those
    /// frames.
    pub proof fn lemma_within_reach(
        &self,
        pm: PhysMem,
        i: int,
        cache: VtdCache,
        allowed: Set<nat>,
        pa: PhysAddr,
    )
        requires
            self.wf(),
            0 <= i < self.units().len(),
            self.dma_within(pm, i, cache, allowed),
            VtdModel::dma_reaches(pm, self.unit_caps(i), cache, pa),
        ensures
            allowed.contains(frame_number(pa) as nat),
    {
        let (caps, rta) = self.unit_caps(i);
        let (req, did) = choose|req: DmaRequest, did: u64|
            dma_may_access(pm, caps, rta, cache, req, did, pa);
        assert(self.units@[i].wf());
        self.units@[i].lemma_supported();
        lemma_access(pm, caps, rta, cache, allowed, req, did, pa);
    }

    /// DMA that unit `i` admits partway through a hide or a reveal, and that may still be in
    /// flight (`p`), is to a frame in `allowed`, and the drain's invalidation drains it: the
    /// unit's caches hold only what hv allows within those frames, and physical memory `pm` holds
    /// the tables after `j` of the writes that took this VT-d's tables to `new`'s. The request is
    /// untranslated, and has the root's domain-id: every context entry in memory gives that
    /// domain-id and translation type 00b, which blocks translated requests, and so does every
    /// IOTLB entry that the caches hold. Every unit drains reads and writes (`supported`).
    pub proof fn lemma_admits_covered(
        &self,
        new: &Self,
        j: nat,
        i: int,
        pm: PhysMem,
        cache: VtdCache,
        allowed: Set<nat>,
        p: PendingDma,
    )
        requires
            self.wf(),
            self.written(new),
            j <= self.writes(new),
            0 <= i < self.units().len(),
            agrees(pm, self.memory_after(new, j)),
            self.dma_within(pm, i, cache, allowed),
            VtdModel::admits(pm, self.unit_caps(i), cache, p),
        ensures
            VtdModel::drain_covers(self.unit_caps(i), p),
            allowed.contains(VtdModel::pending_frame(p)),
    {
        let (caps, rta) = self.unit_caps(i);
        let req = p.req;
        let pa = choose|pa: PhysAddr|
            frame_number(pa) == p.frame && #[trigger] dma_may_access(
                pm,
                caps,
                rta,
                cache,
                req,
                p.did,
                pa,
            );
        assert(self.units@[i].wf());
        self.units@[i].lemma_supported();
        lemma_access(pm, caps, rta, cache, allowed, req, p.did, pa);
        if !exists|e: IotlbCached| #[trigger]
            cache.iotlb.contains(e) && {
                &&& !req.translated && iotlb_usable_for(e, req.source_id, req.addr)
                &&& p.did == e.did && accesses_frame(outcome_through(req, e.t), pa)
            } {
            let (ctx, t) = choose|ctx: ContextEntry, t: Option<SsTranslation>| #[trigger]
                ss_may_translate(pm, caps, cache.ss, ctx, req.addr, t) && {
                    &&& context_may_use(pm, caps, rta, cache.context, req.source_id, ctx)
                    &&& p.did == context_did(ctx)
                    &&& accesses_frame(dma_outcome_with(caps, ctx, req, t), pa)
                };
            lemma_in_memory(pm, caps, rta, cache, allowed, req.source_id, ctx);
            let d = self.domain.lemma_after(&new.domain, j);
            self.lemma_agrees_after(new, j, pm, d);
            self.lemma_contexts(pm, i);
        }
    }

    /// Where physical memory `pm` holds the tables, unit `i`'s caches hold only what hv allows
    /// (`dma_ok`) just when they do so within the mapped and stale frames (`dma_within`).
    pub proof fn lemma_dma_within(&self, pm: PhysMem, i: int, cache: VtdCache)
        requires
            self.wf(),
            0 <= i < self.units().len(),
            agrees(pm, self.memory()),
        ensures
            self.dma_ok(pm, i, cache) <==> self.dma_within(
                pm,
                i,
                cache,
                self.mapped() + self.stale(),
            ),
    {
        self.lemma_agrees(pm);
        self.lemma_memory(pm, i, self.mapped() + self.stale());
    }

    /// Caches that hold only what hv allows within frames `allowed` do so within any frames that
    /// include them, from memory that holds tables through which DMA reaches only those.
    pub proof fn lemma_within_widen(
        &self,
        pm: PhysMem,
        i: int,
        cache: VtdCache,
        allowed: Set<nat>,
        wider: Set<nat>,
    )
        requires
            self.dma_within(pm, i, cache, allowed),
            allowed <= wider,
        ensures
            self.dma_within(pm, i, cache, wider),
    {
        let (caps, rta) = self.unit_caps(i);
        lemma_widen(pm, caps, rta, cache, allowed, wider);
        assert forall|req: DmaRequest, pa: PhysAddr| #[trigger]
            accesses_frame(dma_outcome(pm, caps, rta, req), pa) implies wider.contains(
            frame_number(pa) as nat,
        ) by {
            assert(allowed.contains(frame_number(pa) as nat));
        }
    }

    /// `new`, this VT-d after hides, reveals, drains, and fault reads, gives unit `i` the same
    /// registers, so what its caches hold within any frames is the same for both.
    pub proof fn lemma_within_kept(
        &self,
        new: &Self,
        pm: PhysMem,
        i: int,
        cache: VtdCache,
        allowed: Set<nat>,
    )
        requires
            self.kept_by(new),
            0 <= i < self.units().len(),
        ensures
            new.dma_within(pm, i, cache, allowed) == self.dma_within(pm, i, cache, allowed),
    {
        assert(new.units()[i].spec_caps() == self.units()[i].spec_caps());
    }
}

} // verus!
