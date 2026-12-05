// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What each IOMMU caches from boot's takeover of it to the run loop's start (T4's O1, with
//! VT-d): the base of `memory_ok`'s bound on the IOMMUs' caches, which `lemma_system_start` takes.
//!
//! Boot takes each IOMMU over in turn (hv-iommu's `Unit::start`): it points the IOMMU at hv's root
//! table, then has it invalidate its context-cache globally, then its IOTLB globally, which the
//! IOMMU completes in that order. Until then, the IOMMU may cache anything that firmware's tables
//! gave it. After the context-cache invalidation, it caches only context entries that it reads
//! from hv's tables (`contexts_from`), through fills, evictions, and writes that keep the tables
//! (`window`, `lemma_unit_window`). After the IOTLB invalidation, its caches are within the bound
//! of the domain that boot built (`lemma_unit_takeover`, through the port's `lemma_dma_global`).
//! From then on, its steps keep them within the bound of the domain as it sees it, as through a
//! hold (`hold::units`), up to the run loop's start. With such a takeover of each IOMMU
//! (`Takeover`), every IOMMU's caches are within bounds at the run loop's start
//! (`lemma_units_start`), and the table that `new` built has `memory_ok` if physical memory holds
//! every table then (`Partitions::lemma_memory_start`).

use hv_hwspec::addr::PhysMem;
use hv_hwspec::iotlb::{
    ContextCached, ContextInvalidation, IotlbInvalidation, VtdCache, context_invalidate,
    context_may_cache, iotlb_invalidate,
};
use hv_paging::table::spec::agrees;
use vstd::prelude::*;

use super::hold::units::{UnitStep, UnitTrace, lemma_unit_count, lemma_unit_hold, unit_ok};
use super::units::units_ok;
use super::*;

verus! {

/// IOMMU `i` of domain `d` caches, in `cache`, only context entries that it read from the
/// domain's tables: each is its requester's entry in some memory that holds them.
pub open spec fn contexts_from<I: Iommu>(d: I, i: nat, cache: VtdCache) -> bool {
    forall|c: ContextCached| #[trigger]
        cache.context.contains(c) ==> exists|pn: PhysMem|
            agrees(pn, d.memory()) && #[trigger] context_may_cache(
                pn,
                d.unit_caps(i),
                d.unit_root(i),
                c,
            )
}

/// Trace `w` of an IOMMU starts in domain `d` and only fills, evicts, and sees writes: the window
/// between the IOMMU's global context-cache and IOTLB invalidations, in which boot changes no
/// table.
pub open spec fn window<I: Iommu>(w: UnitTrace<I>, d: I) -> bool {
    &&& (w.doms)(0) == d
    &&& forall|j: int|
        0 <= j < w.len ==> !(#[trigger] (w.steps)(j) is Change) && !((w.steps)(j) is Drain)
}

/// Through its window, IOMMU `i` stays in domain `d` and caches only context entries that it read
/// from the domain's tables: only a fill adds one, from memory that holds them.
pub proof fn lemma_unit_window<I: Iommu>(w: UnitTrace<I>, d: I, i: nat, j: int)
    requires
        w.ok(i),
        window(w, d),
        contexts_from(d, i, (w.caches)(0)),
        0 <= j <= w.len,
    ensures
        (w.doms)(j) == d,
        contexts_from(d, i, (w.caches)(j)),
    decreases j,
{
    if j > 0 {
        lemma_unit_window(w, d, i, j - 1);
        assert(w.step(i, j - 1));
        assert(!((w.steps)(j - 1) is Change) && !((w.steps)(j - 1) is Drain));
        let pm = (w.pm)(j - 1);
        let pre = (w.caches)(j - 1);
        let post = (w.caches)(j);
        assert forall|c: ContextCached| #[trigger] post.context.contains(c) implies exists|
            pn: PhysMem,
        |
            agrees(pn, d.memory()) && #[trigger] context_may_cache(
                pn,
                d.unit_caps(i),
                d.unit_root(i),
                c,
            ) by {
            if !pre.context.contains(c) {
                assert(context_may_cache(pm, d.unit_caps(i), d.unit_root(i), c));
            }
        }
    }
}

/// Boot's takeover of IOMMU `i` leaves its caches within the bound of domain `d`, the one that
/// boot built: the IOMMU completes a global context-cache invalidation, from caches `pre`, then
/// fills, evicts, and sees writes through window `w`, then completes a global IOTLB invalidation,
/// to caches `post`, while physical memory holds the domain's tables.
pub proof fn lemma_unit_takeover<I: Iommu>(
    d: I,
    i: nat,
    pre: VtdCache,
    w: UnitTrace<I>,
    post: VtdCache,
)
    requires
        d.wf(),
        i < d.units(),
        context_invalidate(pre, (w.caches)(0), ContextInvalidation::Global),
        w.ok(i),
        window(w, d),
        agrees((w.pm)(w.len), d.memory()),
        iotlb_invalidate(d.unit_caps(i), (w.caches)(w.len), post, IotlbInvalidation::Global),
    ensures
        unit_ok(d, i, (w.pm)(w.len), post),
{
    lemma_unit_window(w, d, i, w.len);
    d.lemma_dma_global((w.pm)(w.len), i, (w.caches)(w.len), post);
}

/// One IOMMU from boot's takeover of it on: the caches `pre` before its global context-cache
/// invalidation, its `window` up to its global IOTLB invalidation, and its steps after that
/// (`run`).
pub struct Takeover<I> {
    pub pre: VtdCache,
    pub window: UnitTrace<I>,
    pub run: UnitTrace<I>,
}

impl<I: Iommu> Takeover<I> {
    /// IOMMU `i` goes from boot's takeover of it, in domain `d`, the one that boot built, to a
    /// point at which the domain is `d2`, physical memory `pm2`, and its caches `cache2`. Physical
    /// memory holds the domain's tables when the IOMMU completes its IOTLB invalidation.
    pub open spec fn ok(self, i: nat, d: I, d2: I, pm2: PhysMem, cache2: VtdCache) -> bool {
        let w = self.window;
        let r = self.run;
        &&& context_invalidate(self.pre, (w.caches)(0), ContextInvalidation::Global)
        &&& w.ok(i)
        &&& window(w, d)
        &&& agrees((w.pm)(w.len), d.memory())
        &&& iotlb_invalidate(
            d.unit_caps(i),
            (w.caches)(w.len),
            (r.caches)(0),
            IotlbInvalidation::Global,
        )
        &&& r.ok(i)
        &&& (r.doms)(0) == d
        &&& (r.pm)(0) == (w.pm)(w.len)
        &&& (r.doms)(r.len) == d2
        &&& (r.pm)(r.len) == pm2
        &&& (r.caches)(r.len) == cache2
    }
}

/// Each IOMMU `i` of domain `d`, the one that boot built, or of domain `d2` goes from boot's
/// takeover of it to a point at which the domain is `d2`, physical memory `pm2`, and its caches
/// `caches2(i)`, by `tks(i)`. The two domains have the same IOMMUs (`lemma_units_start`).
pub open spec fn taken<I: Iommu>(
    tks: spec_fn(nat) -> Takeover<I>,
    d: I,
    d2: I,
    pm2: PhysMem,
    caches2: spec_fn(nat) -> VtdCache,
) -> bool {
    forall|i: nat|
        #![trigger tks(i)]
        i < d.units() || i < d2.units() ==> tks(i).ok(i, d, d2, pm2, caches2(i))
}

/// From boot's takeover of each IOMMU of domain `d`, the one that boot built, to a point at which
/// the domain is `d2` and physical memory `pm2`, such as the run loop's start, every IOMMU's caches
/// stay within the domain's bound (`taken`). The two domains have as many IOMMUs.
pub proof fn lemma_units_start<I: Iommu>(
    d: I,
    d2: I,
    pm2: PhysMem,
    caches2: spec_fn(nat) -> VtdCache,
    tks: spec_fn(nat) -> Takeover<I>,
)
    requires
        d.wf(),
        taken(tks, d, d2, pm2, caches2),
    ensures
        d2.units() == d.units(),
        units_ok(d2, pm2, caches2),
{
    if d.units() > 0 || d2.units() > 0 {
        let r = tks(0).run;
        lemma_unit_count(r, 0, r.len);
        assert(d2.units() == d.units());
    }
    assert forall|i: nat| i < d2.units() implies #[trigger] d2.dma_ok(pm2, i, caches2(i)) by {
        let tk = tks(i);
        lemma_unit_takeover(d, i, tk.pre, tk.window, (tk.run.caches)(0));
        lemma_unit_hold(tk.run, i, tk.run.len);
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// The table that `new` built has `memory_ok` at the run loop's start, with physical memory
    /// `pm` and the IOMMUs' caches `caches`, given boot's takeover of each IOMMU of domain `d`, the
    /// one that boot built, up to then (`taken`), if physical memory holds every table of the
    /// table then: its EPTs' current memories (H1) and the domain's tables (its IOMMU analog).
    pub proof fn lemma_memory_start<C: CacheModel>(
        &self,
        d: I,
        pm: PhysMem,
        caches: spec_fn(nat) -> VtdCache,
        tks: spec_fn(nat) -> Takeover<I>,
    )
        requires
            d.wf(),
            self.mem_ok::<C>(pm),
            agrees(pm, self.domain().memory()),
            taken(tks, d, self.domain(), pm, caches),
        ensures
            self.memory_ok::<C>(pm, caches),
    {
        lemma_units_start(d, self.domain(), pm, caches, tks);
    }
}

} // verus!
