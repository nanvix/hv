// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What each IOMMU caches from boot's takeover of it to the run loop's start (T4's O1): the base
//! of `memory_ok`'s bound on the IOMMUs' caches, which `lemma_system_start` takes.
//!
//! Boot takes each IOMMU over in turn (hv-iommu's `Unit::start` for VT-d, `start::unit` for
//! AMD-Vi): it points the IOMMU at hv's tables, then has it complete the takeover's
//! invalidations, which the IOMMU completes in order: the first one (the vendor's model's
//! `begins`: VT-d's global context-cache invalidation; AMD-Vi has none) and its last, a global one
//! (`global`: VT-d's global IOTLB invalidation, AMD-Vi's INVALIDATE_IOMMU_ALL). Until the first,
//! the IOMMU may cache anything that firmware's tables gave it. From the first to the last, its
//! caches stay ready for the last (the model's `ready`: VT-d's context-cache holds only entries
//! that it reads from hv's tables), through fills, evictions, and writes that keep the tables
//! (`window`, `lemma_unit_window`). After the last, its caches are within the bound of the domain
//! that boot built (`lemma_unit_takeover`, through the port's `lemma_dma_global`). From then on,
//! its steps keep them within the bound of the domain as it sees it, as through a hold
//! (`hold::units`), up to the run loop's start. With such a takeover of each IOMMU (`Takeover`),
//! every IOMMU's caches are within bounds at the run loop's start (`lemma_units_start`), and the
//! table that `new` built has `memory_ok` if physical memory holds every table then
//! (`Partitions::lemma_memory_start`).

use hv_hwspec::addr::PhysMem;
use hv_paging::table::spec::agrees;
use vstd::prelude::*;

use super::hold::units::{UnitStep, UnitTrace, lemma_unit_count, lemma_unit_hold, unit_ok};
use super::units::units_ok;
use super::*;

verus! {

/// Trace `w` of an IOMMU starts in domain `d` and only fills, evicts, and sees writes: the window
/// between the first and last invalidations of boot's takeover of the IOMMU, in which boot changes
/// no table.
pub open spec fn window<I: Iommu>(w: UnitTrace<I>, d: I) -> bool {
    &&& (w.doms)(0) == d
    &&& forall|j: int|
        0 <= j < w.len ==> {
            let step = #[trigger] (w.steps)(j);
            step is Fill || step is Evict || step is Write
        }
}

/// Through its window, IOMMU `i` stays in domain `d`, and its caches stay ready for the last
/// invalidation of boot's takeover of it: a fill reads memory that holds the domain's tables
/// (`lemma_ready_step`).
pub proof fn lemma_unit_window<I: Iommu>(w: UnitTrace<I>, d: I, i: nat, j: int)
    requires
        w.ok(i),
        window(w, d),
        i < d.units(),
        I::Model::ready(d.unit_caps(i), d.memory(), (w.caches)(0)),
        0 <= j <= w.len,
    ensures
        (w.doms)(j) == d,
        (w.mid)(j) is None,
        I::Model::ready(d.unit_caps(i), d.memory(), (w.caches)(j)),
    decreases j,
{
    if j > 0 {
        lemma_unit_window(w, d, i, j - 1);
        assert(w.step(i, j - 1));
        let step = (w.steps)(j - 1);
        assert(step is Fill || step is Evict || step is Write);
        if !((w.steps)(j - 1) is Write) {
            d.lemma_ready_step(i, (w.pm)(j - 1), (w.caches)(j - 1), (w.caches)(j));
        }
    }
}

/// Boot's takeover of IOMMU `i` leaves its caches within the bound of domain `d`, the one that
/// boot built: the IOMMU completes the takeover's first invalidation, from caches `pre`, then
/// fills, evicts, and sees writes through window `w`, then completes its last, a global one, to
/// caches `post`, while physical memory holds the domain's tables.
pub proof fn lemma_unit_takeover<I: Iommu>(
    d: I,
    i: nat,
    pre: I::Cache,
    w: UnitTrace<I>,
    post: I::Cache,
)
    requires
        d.wf(),
        i < d.units(),
        I::Model::begins(pre, (w.caches)(0)),
        w.ok(i),
        window(w, d),
        agrees((w.pm)(w.len), d.memory()),
        I::Model::global(d.unit_caps(i), (w.caches)(w.len), post),
    ensures
        unit_ok(d, i, (w.pm)(w.len), post),
{
    d.lemma_ready_begins(i, pre, (w.caches)(0));
    lemma_unit_window(w, d, i, w.len);
    d.lemma_dma_global((w.pm)(w.len), i, (w.caches)(w.len), post);
}

/// One IOMMU from boot's takeover of it on: the caches `pre` before the takeover's first
/// invalidation, its `window` up to its last, and its steps after that (`run`).
pub struct Takeover<I: Iommu> {
    pub pre: I::Cache,
    pub window: UnitTrace<I>,
    pub run: UnitTrace<I>,
}

impl<I: Iommu> Takeover<I> {
    /// IOMMU `i` goes from boot's takeover of it, in domain `d`, the one that boot built, to a
    /// point at which the domain is `d2`, physical memory `pm2`, and its caches `cache2`. Physical
    /// memory holds the domain's tables when the IOMMU completes the takeover's last invalidation.
    pub open spec fn ok(self, i: nat, d: I, d2: I, pm2: PhysMem, cache2: I::Cache) -> bool {
        let w = self.window;
        let r = self.run;
        &&& I::Model::begins(self.pre, (w.caches)(0))
        &&& w.ok(i)
        &&& window(w, d)
        &&& agrees((w.pm)(w.len), d.memory())
        &&& I::Model::global(d.unit_caps(i), (w.caches)(w.len), (r.caches)(0))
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
    caches2: spec_fn(nat) -> I::Cache,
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
    caches2: spec_fn(nat) -> I::Cache,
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
        caches: spec_fn(nat) -> I::Cache,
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
