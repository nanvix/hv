// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The IOMMUs' own steps keep what each one caches within bounds, `memory_ok`'s third part (T4's
//! O1, with VT-d), as `partition::o1::cpu`'s lemmas do for the CPUs' caches.
//!
//! Between calls, an IOMMU may fill a cache entry at any time, from the tables that physical
//! memory holds, and may evict any entry (`lemma_unit_fill`, `lemma_unit_evict`). hv's calls
//! change the root's identity domain only through its port, whose lemmas carry each IOMMU's bound
//! across them, and every domain call keeps the IOMMUs, their capabilities, root tables and
//! domain-id (`same_units`):
//! - hides and reveals keep the bound, in the memory that holds the new tables (`lemma_dma_kept`);
//! - once an IOMMU completes a drain's invalidation, its caches are within the new domain's bound
//!   (`lemma_dma_drain`);
//! - a fault read keeps the bound, since the domain lets DMA reach the same frames
//!   (`lemma_dma_same`).
//!
//! `lemma_units_kept`, `lemma_units_drained` and `lemma_units_same` state those for every IOMMU of
//! the table's domain.

use hv_hwspec::addr::PhysMem;
use hv_hwspec::iotlb::{IotlbInvalidation, VtdCache, iotlb_invalidate, vtd_evicts, vtd_fill};
use hv_paging::table::spec::agrees;
use vstd::prelude::*;

use super::*;
use crate::ports::same_units;

verus! {

/// `caches`, with IOMMU `i`'s caches replaced by `cache`.
pub open spec fn with_unit(caches: spec_fn(nat) -> VtdCache, i: nat, cache: VtdCache) -> spec_fn(
    nat,
) -> VtdCache {
    |j: nat|
        if j == i {
            cache
        } else {
            caches(j)
        }
}

/// What each IOMMU `i` of domain `iommu` caches, `caches(i)`, is within the domain's bound with
/// physical memory `pm`.
pub open spec fn units_ok<I: Iommu>(
    iommu: I,
    pm: PhysMem,
    caches: spec_fn(nat) -> VtdCache,
) -> bool {
    forall|i: nat| i < iommu.units() ==> #[trigger] iommu.dma_ok(pm, i, caches(i))
}

/// Domain `new` lets DMA reach every frame that domain `old` does, translated or stale.
pub open spec fn widens<I: Iommu>(old: I, new: I) -> bool {
    old.view().dom() + old.stale() <= new.view().dom() + new.stale()
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// A fill by IOMMU `i`, from the tables that physical memory `pm` holds, keeps `memory_ok`.
    pub proof fn lemma_unit_fill<C: CacheModel>(
        &self,
        pm: PhysMem,
        caches: spec_fn(nat) -> VtdCache,
        i: nat,
        post: VtdCache,
    )
        requires
            self.wf(),
            self.memory_ok::<C>(pm, caches),
            i < self.domain().units(),
            vtd_fill(pm, self.domain().unit_caps(i), self.domain().unit_root(i), caches(i), post),
        ensures
            self.memory_ok::<C>(pm, with_unit(caches, i, post)),
    {
        self.domain().lemma_dma_fill(pm, i, caches(i), post);
        let caches2 = with_unit(caches, i, post);
        assert forall|j: nat| j < self.domain().units() implies #[trigger] self.domain().dma_ok(
            pm,
            j,
            caches2(j),
        ) by {
            if j != i {
                assert(caches2(j) == caches(j));
            }
        }
    }

    /// Evictions by IOMMU `i` keep `memory_ok`.
    pub proof fn lemma_unit_evict<C: CacheModel>(
        &self,
        pm: PhysMem,
        caches: spec_fn(nat) -> VtdCache,
        i: nat,
        post: VtdCache,
    )
        requires
            self.memory_ok::<C>(pm, caches),
            i < self.domain().units(),
            vtd_evicts(caches(i), post),
        ensures
            self.memory_ok::<C>(pm, with_unit(caches, i, post)),
    {
        self.domain().lemma_dma_evict(pm, i, caches(i), post);
        let caches2 = with_unit(caches, i, post);
        assert forall|j: nat| j < self.domain().units() implies #[trigger] self.domain().dma_ok(
            pm,
            j,
            caches2(j),
        ) by {
            if j != i {
                assert(caches2(j) == caches(j));
            }
        }
    }
}

/// hv's hides and reveals, from domain `old` to domain `new`, keep every IOMMU's caches within
/// bounds, in physical memory `pn` that holds the new domain's tables as `pm` held the old one's.
pub proof fn lemma_units_kept<I: Iommu>(
    old: I,
    new: I,
    pm: PhysMem,
    pn: PhysMem,
    caches: spec_fn(nat) -> VtdCache,
)
    requires
        old.wf(),
        new.wf(),
        old.kept_by(&new),
        same_units(&old, &new),
        widens(old, new),
        agrees(pm, old.memory()),
        agrees(pn, new.memory()),
        units_ok(old, pm, caches),
    ensures
        units_ok(new, pn, caches),
{
    assert forall|i: nat| i < new.units() implies #[trigger] new.dma_ok(pn, i, caches(i)) by {
        old.lemma_dma_kept(&new, i, pm, pn, caches(i));
    }
}

/// Once every IOMMU of domain `old` has completed a drain's invalidation of the domain's IOTLB
/// entries, from caches `caches` to `drained`, each one's caches are within the bound of domain
/// `new`, whose IOMMUs are the same, whatever it translates or hid.
pub proof fn lemma_units_drained<I: Iommu>(
    old: I,
    new: I,
    pm: PhysMem,
    caches: spec_fn(nat) -> VtdCache,
    drained: spec_fn(nat) -> VtdCache,
)
    requires
        old.wf(),
        new.wf(),
        same_units(&old, &new),
        units_ok(old, pm, caches),
        forall|i: nat|
            i < old.units() ==> #[trigger] iotlb_invalidate(
                old.unit_caps(i),
                caches(i),
                drained(i),
                IotlbInvalidation::Domain { did: old.did() },
            ),
    ensures
        units_ok(new, pm, drained),
{
    assert forall|i: nat| i < new.units() implies #[trigger] new.dma_ok(pm, i, drained(i)) by {
        old.lemma_dma_drain(&new, pm, i, caches(i), drained(i));
    }
}

/// A domain call that keeps the IOMMUs and lets DMA reach every frame that it did, such as a fault
/// read, keeps every IOMMU's caches within bounds in the same physical memory.
pub proof fn lemma_units_same<I: Iommu>(
    old: I,
    new: I,
    pm: PhysMem,
    caches: spec_fn(nat) -> VtdCache,
)
    requires
        old.wf(),
        new.wf(),
        same_units(&old, &new),
        widens(old, new),
        units_ok(old, pm, caches),
    ensures
        units_ok(new, pm, caches),
{
    assert forall|i: nat| i < new.units() implies #[trigger] new.dma_ok(pm, i, caches(i)) by {
        old.lemma_dma_same(&new, pm, i, caches(i));
    }
}

} // verus!
