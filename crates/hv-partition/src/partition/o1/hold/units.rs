// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What each IOMMU caches through one hold of the partition table's lock (T4's O1, with VT-d):
//! `memory_ok`'s bound on the IOMMUs' caches at the hold's end, as `o1::hold`'s traces give what
//! the CPUs cache.
//!
//! While a call holds the table's lock, the IOMMUs go on: each fills its caches from the tables
//! that physical memory holds and evicts from them, guests, devices and hv write memory, and hv's
//! calls change the root's identity domain. A trace of one IOMMU through a hold (`UnitTrace`)
//! lists its steps (`unit_step`), each with the domain as the IOMMU sees it then:
//! - a fill, while physical memory holds the domain's tables. That is a hypothesis, as H1 is for
//!   the CPUs' fills, and it leaves out a fill while hv is partway through a hide or a reveal
//!   (composition.md);
//! - an eviction;
//! - a write that keeps what memory holds of the domain's tables;
//! - a hide, a reveal, or a fault read, after which memory holds the new domain's tables and DMA
//!   may reach every frame that it could, translated or stale (`kept_by`, `widens`);
//! - the IOMMU's own invalidation in a drain, after which it sees the drained domain.
//!
//! Each step keeps the IOMMU's caches within the bound of the domain as it sees it
//! (`lemma_unit_step`), so they stay within it through the trace (`lemma_unit_hold`). With a trace
//! for each IOMMU, the hold keeps them all within the bound of the domain that it leaves
//! (`lemma_units_hold`), and so keeps `memory_ok` if physical memory holds every table at the
//! hold's end (`Partitions::lemma_memory_hold`).

use hv_hwspec::addr::PhysMem;
use hv_hwspec::iotlb::{IotlbInvalidation, VtdCache, iotlb_invalidate, vtd_evicts, vtd_fill};
use hv_paging::table::spec::agrees;
use vstd::prelude::*;

use super::super::units::{units_ok, widens};
use super::super::*;
use crate::ports::same_units;

verus! {

/// A step of one IOMMU during a hold of the partition table's lock.
pub enum UnitStep {
    /// The IOMMU fills its caches from the tables that physical memory holds.
    Fill,
    /// The IOMMU evicts entries from its caches.
    Evict,
    /// Physical memory changes by a write that misses the domain's tables: a guest's, a device's,
    /// or one of hv's stores to its other tables.
    Write,
    /// hv hides or reveals a frame, or reads a fault, through the port, whose contracts keep the
    /// domain's IOMMUs and what it had (`same_units`, `kept_by`), and let DMA reach every frame
    /// that it could (`widens`). hv's stores to the domain's tables land as the new domain's
    /// memory says.
    Change,
    /// The IOMMU completes a drain's invalidation of the domain's IOTLB entries, and sees the
    /// drained domain from then on, before the drain returns. A drain keeps the domain's tables
    /// (`memory()`), so whatever the IOMMU fills between its invalidation and the drain's return
    /// reads the drained domain's tables. A drain that times out stops hv, so no trace takes one.
    Drain,
}

/// Whether step `step` of IOMMU `i` takes the domain as the IOMMU sees it from `d` to `d2`,
/// physical memory from `pm` to `pm2`, and the IOMMU's caches from `pre` to `post`.
pub open spec fn unit_step<I: Iommu>(
    step: UnitStep,
    i: nat,
    d: I,
    d2: I,
    pm: PhysMem,
    pm2: PhysMem,
    pre: VtdCache,
    post: VtdCache,
) -> bool {
    match step {
        UnitStep::Fill => {
            &&& d2 == d
            &&& pm2 == pm
            &&& agrees(pm, d.memory())
            &&& vtd_fill(pm, d.unit_caps(i), d.unit_root(i), pre, post)
        },
        UnitStep::Evict => d2 == d && pm2 == pm && vtd_evicts(pre, post),
        UnitStep::Write => {
            &&& d2 == d
            &&& post == pre
            &&& agrees(pm, d.memory())
            &&& agrees(pm2, d.memory())
        },
        UnitStep::Change => {
            &&& post == pre
            &&& d2.wf()
            &&& d.kept_by(&d2)
            &&& same_units(&d, &d2)
            &&& widens(d, d2)
            &&& agrees(pm, d.memory())
            &&& agrees(pm2, d2.memory())
        },
        UnitStep::Drain => {
            &&& pm2 == pm
            &&& d2.wf()
            &&& same_units(&d, &d2)
            &&& iotlb_invalidate(
                d.unit_caps(i),
                pre,
                post,
                IotlbInvalidation::Domain { did: d.did() },
            )
        },
    }
}

/// IOMMU `i` of domain `d`, a well-formed one, caches `cache`, within the domain's bound with
/// physical memory `pm`.
pub open spec fn unit_ok<I: Iommu>(d: I, i: nat, pm: PhysMem, cache: VtdCache) -> bool {
    &&& d.wf()
    &&& i < d.units()
    &&& d.dma_ok(pm, i, cache)
}

/// One IOMMU through a hold of the partition table's lock: its caches `caches(0)` to
/// `caches(len)`, the domain as it sees it, `doms(0)` to `doms(len)`, and physical memory `pm(0)`
/// to `pm(len)`, step `j` being `steps(j)`.
pub struct UnitTrace<I> {
    pub caches: spec_fn(int) -> VtdCache,
    pub doms: spec_fn(int) -> I,
    pub pm: spec_fn(int) -> PhysMem,
    pub steps: spec_fn(int) -> UnitStep,
    pub len: int,
}

impl<I: Iommu> UnitTrace<I> {
    /// Step `j` is one of IOMMU `i`'s (`unit_step`).
    pub open spec fn step(self, i: nat, j: int) -> bool {
        unit_step(
            (self.steps)(j),
            i,
            (self.doms)(j),
            (self.doms)(j + 1),
            (self.pm)(j),
            (self.pm)(j + 1),
            (self.caches)(j),
            (self.caches)(j + 1),
        )
    }

    /// Each of the trace's steps is one of IOMMU `i`'s.
    pub open spec fn ok(self, i: nat) -> bool {
        &&& 0 <= self.len
        &&& forall|j: int| 0 <= j < self.len ==> #[trigger] self.step(i, j)
    }
}

/// Each IOMMU `i` of domain `old` or `new` goes through a hold of the table's lock by trace
/// `utrs(i)`: from `old`, physical memory `pm` and its caches `caches(i)` at the hold's start, to
/// `new`, `pm2` and `caches2(i)` at its end. The two domains have the same IOMMUs
/// (`lemma_units_hold`).
pub open spec fn traced<I: Iommu>(
    utrs: spec_fn(nat) -> UnitTrace<I>,
    old: I,
    new: I,
    pm: PhysMem,
    pm2: PhysMem,
    caches: spec_fn(nat) -> VtdCache,
    caches2: spec_fn(nat) -> VtdCache,
) -> bool {
    forall|i: nat|
        #![trigger utrs(i)]
        i < old.units() || i < new.units() ==> {
            let tr = utrs(i);
            &&& tr.ok(i)
            &&& (tr.doms)(0) == old
            &&& (tr.pm)(0) == pm
            &&& (tr.caches)(0) == caches(i)
            &&& (tr.doms)(tr.len) == new
            &&& (tr.pm)(tr.len) == pm2
            &&& (tr.caches)(tr.len) == caches2(i)
        }
}

/// A step keeps IOMMU `i`'s caches within the bound of the domain as it sees it.
pub proof fn lemma_unit_step<I: Iommu>(
    step: UnitStep,
    i: nat,
    d: I,
    d2: I,
    pm: PhysMem,
    pm2: PhysMem,
    pre: VtdCache,
    post: VtdCache,
)
    requires
        unit_step(step, i, d, d2, pm, pm2, pre, post),
        unit_ok(d, i, pm, pre),
    ensures
        unit_ok(d2, i, pm2, post),
{
    match step {
        UnitStep::Fill => d.lemma_dma_fill(pm, i, pre, post),
        UnitStep::Evict => d.lemma_dma_evict(pm, i, pre, post),
        UnitStep::Write => d.lemma_dma_framed(pm, pm2, i, pre),
        UnitStep::Change => d.lemma_dma_kept(&d2, i, pm, pm2, pre),
        UnitStep::Drain => d.lemma_dma_drain(&d2, pm, i, pre, post),
    }
}

/// The domain as IOMMU `i` sees it has as many IOMMUs through the first `j` steps of its trace.
pub proof fn lemma_unit_count<I: Iommu>(tr: UnitTrace<I>, i: nat, j: int)
    requires
        tr.ok(i),
        0 <= j <= tr.len,
    ensures
        (tr.doms)(j).units() == (tr.doms)(0).units(),
    decreases j,
{
    if j > 0 {
        lemma_unit_count(tr, i, j - 1);
        assert(tr.step(i, j - 1));
    }
}

/// IOMMU `i`'s caches stay within the bound of the domain as it sees it through the first `j`
/// steps of its trace.
pub proof fn lemma_unit_hold<I: Iommu>(tr: UnitTrace<I>, i: nat, j: int)
    requires
        tr.ok(i),
        unit_ok((tr.doms)(0), i, (tr.pm)(0), (tr.caches)(0)),
        0 <= j <= tr.len,
    ensures
        unit_ok((tr.doms)(j), i, (tr.pm)(j), (tr.caches)(j)),
    decreases j,
{
    if j > 0 {
        lemma_unit_hold(tr, i, j - 1);
        assert(tr.step(i, j - 1));
        lemma_unit_step(
            (tr.steps)(j - 1),
            i,
            (tr.doms)(j - 1),
            (tr.doms)(j),
            (tr.pm)(j - 1),
            (tr.pm)(j),
            (tr.caches)(j - 1),
            (tr.caches)(j),
        );
    }
}

/// A hold that takes the root's identity domain from `old` to `new`, and physical memory from `pm`
/// to `pm2`, keeps each IOMMU's caches within the domain's bound, given a trace of each IOMMU
/// through it (`traced`). The two domains have as many IOMMUs.
pub proof fn lemma_units_hold<I: Iommu>(
    old: I,
    new: I,
    pm: PhysMem,
    pm2: PhysMem,
    caches: spec_fn(nat) -> VtdCache,
    caches2: spec_fn(nat) -> VtdCache,
    utrs: spec_fn(nat) -> UnitTrace<I>,
)
    requires
        old.wf(),
        units_ok(old, pm, caches),
        traced(utrs, old, new, pm, pm2, caches, caches2),
    ensures
        new.units() == old.units(),
        units_ok(new, pm2, caches2),
{
    if old.units() > 0 || new.units() > 0 {
        let tr = utrs(0);
        lemma_unit_count(tr, 0, tr.len);
        assert(new.units() == old.units());
    }
    assert forall|i: nat| i < new.units() implies #[trigger] new.dma_ok(pm2, i, caches2(i)) by {
        let tr = utrs(i);
        assert(old.dma_ok(pm, i, caches(i)));
        lemma_unit_hold(tr, i, tr.len);
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// A hold of the table's lock that leaves table `t2` and physical memory `pm2` keeps
    /// `memory_ok`, given a trace of each IOMMU through it (`traced`), if physical memory holds
    /// every table of `t2` at the hold's end: its EPTs' current memories (H1) and the domain's
    /// tables (its IOMMU analog).
    pub(in crate::partition) proof fn lemma_memory_hold<C: CacheModel>(
        &self,
        t2: Self,
        pm: PhysMem,
        pm2: PhysMem,
        caches: spec_fn(nat) -> VtdCache,
        caches2: spec_fn(nat) -> VtdCache,
        utrs: spec_fn(nat) -> UnitTrace<I>,
    )
        requires
            self.wf(),
            self.memory_ok::<C>(pm, caches),
            t2.mem_ok::<C>(pm2),
            agrees(pm2, t2.domain().memory()),
            traced(utrs, self.domain(), t2.domain(), pm, pm2, caches, caches2),
        ensures
            t2.memory_ok::<C>(pm2, caches2),
    {
        lemma_units_hold(self.domain(), t2.domain(), pm, pm2, caches, caches2, utrs);
    }
}

} // verus!
