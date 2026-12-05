// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The quarantine's window for `cpu`'s releases (T4's O1 and O3): a table that hv dropped from a
//! child's EPT is in no memory of that EPT from the start of the child's generation on, until the
//! invalidation that follows the unmap releases it (`unreached`).
//!
//! An unmap that drops a table gives it up before it returns: it's out of the EPT's last memory
//! (`lemma_tables`). The unmap then gives the child the next generation, which starts at that
//! memory. Until the invalidation is done, only the same execution's unmaps and changes of rights
//! change the child's EPT, and their memories only lose frames (`shrinking`): a rep that takes
//! frames carries the invalidation out first. So no memory from the generation's start on holds
//! the table, and no walk of one reaches it (`lemma_release_ok`): that's what `lemma_cpu_release`
//! takes of a CPU whose pair is current, as every live pair is once the wait has returned.

use hv_hwspec::ept::eptrta;
use hv_paging::ept::Ept;
use hv_paging::ept::cache::walks_ok;
use hv_paging::table::proofs::{lemma_shrinking, lemma_visits_dom};
use hv_paging::table::spec::{shrinking, unvisited, visits, walk_wf};
use hv_spec::prim::*;
use vstd::prelude::*;

use super::super::spec::started;
use super::*;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// The tables that hv dropped from a child's EPT and hasn't released are in no memory of that
    /// EPT from the start of the child's generation on.
    pub open(super) spec fn unreached(&self) -> bool {
        forall|p: PartitionId, t: u64, k: int|
            #![trigger self.dead()(p).contains(t), self.ept_history(p)[k]]
            self.live(p) && self.dead()(p).contains(t) && self.start(p, self.generation(p)) <= k
                < self.ept_history(p).len() ==> !self.ept_history(p)[k].contains_key(t)
    }
}

impl<A: AddressSpace<F = Ept>, S: Shootdown, E: RootEpt<F = Ept>, I: Iommu, V: Vps> Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    /// What `lemma_cpu_release` takes of child `p`'s EPT to release table `t`, which hv dropped
    /// from it, for a CPU whose pair for `p` is current: from the start of p's generation on, walks
    /// from the root that `eptp` locates read only well-formed entries, and none reaches `t`.
    pub proof fn lemma_release_ok(&self, p: PartitionId, t: u64, eptp: u64)
        requires
            self.caches_safe(),
            self.live(p),
            self.dead()(p).contains(t),
            eptrta(eptp) == self.ept_rta(p),
        ensures
            0 <= self.start(p, self.generation(p)) < self.ept_history(p).len(),
            forall|k: int|
                #![trigger self.ept_history(p)[k]]
                self.start(p, self.generation(p)) <= k < self.ept_history(p).len() ==> {
                    &&& walks_ok(
                        self.ept_history(p)[k],
                        eptp,
                        self.ept_max_leaf(p),
                        self.ept_max_phys(p),
                    )
                    &&& unvisited::<Ept>(self.ept_history(p)[k], eptrta(eptp), 4, t)
                },
    {
        let g = self.generation(p);
        let h = self.ept_history(p);
        let (ml, mp) = (self.ept_max_leaf(p), self.ept_max_phys(p));
        self.lemma_walks(p, g, eptp);
        assert forall|k: int| #![trigger h[k]] self.start(p, g) <= k < h.len() implies {
            &&& walks_ok(h[k], eptp, ml, mp)
            &&& unvisited::<Ept>(h[k], eptrta(eptp), 4, t)
        } by {
            assert(walks_ok(h[k], eptp, ml, mp));
            assert(!h[k].contains_key(t));
            assert forall|va: u64| !#[trigger] visits::<Ept>(h[k], eptrta(eptp), 4, va, t) by {
                if visits::<Ept>(h[k], eptrta(eptp), 4, va, t) {
                    assert(walk_wf::<Ept>(h[k], eptrta(eptp), 4, va, ml, mp));
                    lemma_visits_dom::<Ept>(h[k], eptrta(eptp), 4, va, t, ml, mp);
                }
            }
        }
    }
}

/// A table with no quarantined frame keeps them unreached.
pub(in crate::partition) proof fn lemma_unreached_none<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(t: Partitions<A, S, E, I, V>)
    requires
        forall|f: Frame| !#[trigger] t.quarantine@.contains_key(f),
    ensures
        t.unreached(),
{
    assert forall|p: PartitionId, a: u64| !#[trigger] t.dead()(p).contains(a) by {
        assert(!t.quarantine@.contains_key((a / 4096) as nat));
    }
}

/// A table whose quarantine holds only frames that it held, with their partitions, and whose
/// children keep their EPTs, generations and starts, some of them going away, keeps the quarantined
/// tables unreached. The root's EPT may change.
pub(in crate::partition) proof fn lemma_unreached_kept<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>)
    requires
        before.unreached(),
        forall|f: Frame| #[trigger]
            after.quarantine@.contains_key(f) ==> before.quarantine@.contains_key(f)
                && after.quarantine@[f] == before.quarantine@[f],
        forall|p: PartitionId| #[trigger]
            after.live(p) ==> before.live(p) && after.child(p).space == before.child(p).space
                && after.generation(p) == before.generation(p),
        forall|p: PartitionId, u: nat|
            p != ROOT ==> #[trigger] after.start(p, u) == before.start(p, u),
    ensures
        after.unreached(),
{
    assert forall|p: PartitionId, a: u64, k: int|
        #![trigger after.dead()(p).contains(a), after.ept_history(p)[k]]
        after.live(p) && after.dead()(p).contains(a) && after.start(p, after.generation(p)) <= k
            < after.ept_history(p).len() implies !after.ept_history(p)[k].contains_key(a) by {
        assert(before.dead()(p).contains(a));
        assert(after.start(p, after.generation(p)) == before.start(p, before.generation(p)));
        assert(before.ept_history(p) == after.ept_history(p));
    }
}

/// A rep that changed child `p`'s EPT through memories that only lose frames, and whose
/// quarantine then took frames that left p's tables, keeps the quarantined tables unreached, once
/// it gave `p` the next generations, which start at its EPT's current memory. Without a new
/// generation, the quarantine takes no frame.
pub(in crate::partition) proof fn lemma_unreached_child<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>, p: PartitionId)
    requires
        before.unreached(),
        before.discs(),
        before.live(p),
        after.live(p),
        after.child(p).space.wf(),
        before.child(p).space.history() == after.child(p).space.history() || ({
            let h1 = before.child(p).space.history();
            let h2 = after.child(p).space.history();
            &&& h1.len() <= h2.len()
            &&& forall|j: int| 0 <= j < h1.len() ==> #[trigger] h2[j] == h1[j]
            &&& shrinking(h2, h1.len() - 1)
        }),
        forall|f: Frame| #[trigger]
            after.quarantine@.contains_key(f) ==> (before.quarantine@.contains_key(f)
                && after.quarantine@[f] == before.quarantine@[f]) || (before.generation(p)
                < after.generation(p) && after.quarantine@[f] == p && !after.child(
                p,
            ).space.tables().contains(f)),
        forall|q: PartitionId| #[trigger]
            after.live(q) ==> before.live(q) && (q != p ==> after.generation(q)
                == before.generation(q) && after.child(q).space == before.child(q).space),
        before.generation(p) <= after.generation(p),
        (after.from == before.from && after.generation(p) == before.generation(p)) || after.from@
            == started(
            before.from@,
            p,
            before.generation(p) + 1,
            after.generation(p),
            (after.child(p).space.memories().len() - 1) as nat,
        ),
    ensures
        after.unreached(),
{
    let h1 = before.child(p).space.history();
    let h2 = after.child(p).space.history();
    let n = h1.len() - 1;
    after.child(p).space.lemma_current();
    after.child(p).space.lemma_tables();
    assert(0 <= before.start(p, before.generation(p)) <= n);
    assert forall|q: PartitionId, a: u64, k: int|
        #![trigger after.dead()(q).contains(a), after.ept_history(q)[k]]
        after.live(q) && after.dead()(q).contains(a) && after.start(q, after.generation(q)) <= k
            < after.ept_history(q).len() implies !after.ept_history(q)[k].contains_key(a) by {
        let f = (a / 4096) as nat;
        assert(after.quarantine@.contains_key(f) && after.quarantine@[f] == q);
        if before.quarantine@.contains_key(f) && after.quarantine@[f] == before.quarantine@[f] {
            assert(before.dead()(q).contains(a));
            if q != p {
                assert(after.start(q, after.generation(q)) == before.start(
                    q,
                    before.generation(q),
                ));
                assert(before.ept_history(q) == after.ept_history(q));
                assert(!before.ept_history(q)[k].contains_key(a));
            } else {
                // The table was out of the memories from the old generation's start on, the last
                // one included, and the rep's memories only lost frames since.
                assert(before.ept_history(p) == h1);
                assert(after.ept_history(p) == h2);
                assert(!before.ept_history(p)[n].contains_key(a));
                if k <= n {
                    assert(before.start(p, before.generation(p)) <= k);
                    assert(!before.ept_history(p)[k].contains_key(a));
                    assert(h2[k] == h1[k]);
                } else {
                    lemma_shrinking(h2, n, n, k);
                    assert(h2[n] == h1[n]);
                }
            }
        } else {
            // The rep took it: it's no table of p's anymore, so its last memory doesn't hold it,
            // and p's new generation starts there.
            assert(q == p);
            assert(after.ept_history(p) == h2);
            assert(after.start(p, after.generation(p)) == h2.len() - 1);
            assert(k == h2.len() - 1);
            assert(!after.child(p).space.tables().contains(f));
            assert(h2[k] == h2.last());
            assert(!h2.last().contains_key(a));
        }
    }
}

} // verus!
