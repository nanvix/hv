// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What one hold of the partition table's lock keeps of the table that it found, besides
//! refinement (T4's O1): what the run loop's invariant takes of each of hv's calls, and what
//! hv-hypercall's `Model::kept` is for the table.
//!
//! Each partition that the hold leaves in the table keeps its EPT's root table and bounds, and its
//! EPT's history grows only by steps that keep what hardware that walks it relies on
//! (`table::extends`). Its generations only grow, each keeping the memory at which it began, and
//! its release index only grows, or moves to a memory that the hold reached. A deleted child's
//! identifier is reused, so the table counts the children that held each one (`incarnation`): a
//! child that the hold created is a later one, of which the table that it found knew nothing.
//! The root's identity domain keeps its IOMMUs and the links between its tables, and until a drain
//! succeeds, DMA reaches every frame that it reached.

use hv_spec::prim::*;
use vstd::prelude::*;

use super::super::spec::{incarnated, started};
use super::table::{extends, lemma_extends};
use super::units::widens;
use super::*;
use crate::ports::same_units;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// Partition `p` of `old` is still in this table: the root, or a child that has held its
    /// identifier since.
    pub(in crate::partition) open spec fn same_partition(&self, old: Self, p: PartitionId) -> bool {
        p == ROOT || (old.live(p) && self.live(p) && self.incarnation(p) == old.incarnation(p))
    }

    /// Partition `p`'s EPT keeps what `old` had of it: its root table and bounds, and a history
    /// that extends old's. p's generations grew, keeping the memories at which old's began, and
    /// its release index grew, or reached old's last memory.
    pub(in crate::partition) open spec fn ept_kept(&self, old: Self, p: PartitionId) -> bool {
        &&& self.ept_rta(p) == old.ept_rta(p)
        &&& self.ept_max_leaf(p) == old.ept_max_leaf(p)
        &&& self.ept_max_phys(p) == old.ept_max_phys(p)
        &&& (self.ept_history(p) == old.ept_history(p) || extends(
            old.ept_history(p),
            self.ept_history(p),
            old.ept_rta(p),
            old.ept_max_leaf(p),
            old.ept_max_phys(p),
        ))
        &&& old.generation(p) <= self.generation(p)
        &&& forall|t: nat| t <= old.generation(p) ==> #[trigger] self.start(p, t) == old.start(p, t)
        &&& (old.released_at(p) <= self.released_at(p) || old.ept_history(p).len() - 1
            <= self.released_at(p))
    }
}

/// Domain `new` keeps what domain `old` had: the same IOMMUs, and the entries of old's tables that
/// link tables (`kept_by`). Its drains only grow, and until one succeeds, DMA reaches every frame
/// that it reached in `old` (`widens`).
pub(in crate::partition) open spec fn domain_kept<I: Iommu>(old: I, new: I) -> bool {
    new == old || (same_units(&old, &new) && old.kept_by(&new) && old.drains() <= new.drains() && (
    new.drains() == old.drains() ==> widens(old, new)))
}

/// Table `t2`, which a hold of the lock left, keeps what the run loop's invariant needs of table
/// `t`, which it found: every partition of `t` that's still in `t2` keeps its EPT, every other
/// child of `t2` is a later incarnation of its identifier, and the root's identity domain keeps
/// its IOMMUs and its tables' links.
pub open(in crate::partition) spec fn kept<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(t2: Partitions<A, S, E, I, V>, t: Partitions<A, S, E, I, V>) -> bool {
    &&& forall|p: PartitionId| #[trigger] t2.incarnation(p) >= t.incarnation(p)
    &&& forall|p: PartitionId| #[trigger] t2.same_partition(t, p) ==> t2.ept_kept(t, p)
    &&& forall|p: PartitionId|
        t2.live(p) && !#[trigger] t2.same_partition(t, p) ==> t2.incarnation(p) > t.incarnation(p)
    &&& domain_kept(t.domain(), t2.domain())
}

/// A table keeps itself.
pub proof fn lemma_kept_refl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t: Partitions<A, S, E, I, V>,
)
    ensures
        kept(t, t),
{
}

/// Holds after holds keep the table that the first found.
pub proof fn lemma_kept_trans<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t3: Partitions<A, S, E, I, V>,
    t2: Partitions<A, S, E, I, V>,
    t1: Partitions<A, S, E, I, V>,
)
    requires
        kept(t3, t2),
        kept(t2, t1),
    ensures
        kept(t3, t1),
{
    assert forall|p: PartitionId| #[trigger] t3.incarnation(p) >= t1.incarnation(p) by {
        assert(t3.incarnation(p) >= t2.incarnation(p));
        assert(t2.incarnation(p) >= t1.incarnation(p));
    }
    assert forall|p: PartitionId| #[trigger] t3.same_partition(t1, p) implies t3.ept_kept(
        t1,
        p,
    ) by {
        assert(t3.incarnation(p) >= t2.incarnation(p));
        assert(t2.incarnation(p) >= t1.incarnation(p));
        if p != ROOT && !t2.live(p) {
            // A child that went away and came back is a later incarnation, not t1's.
            assert(!t3.same_partition(t2, p));
        }
        assert(t2.same_partition(t1, p));
        assert(t3.same_partition(t2, p));
        lemma_ept_kept_trans(t3, t2, t1, p);
    }
    assert forall|p: PartitionId|
        t3.live(p) && !#[trigger] t3.same_partition(t1, p) implies t3.incarnation(p)
        > t1.incarnation(p) by {
        assert(t3.incarnation(p) >= t2.incarnation(p));
        assert(t2.incarnation(p) >= t1.incarnation(p));
        if t3.same_partition(t2, p) {
            assert(t2.live(p) && !t2.same_partition(t1, p));
        } else {
            assert(t3.incarnation(p) > t2.incarnation(p));
        }
    }
    lemma_domain_kept_trans(t1.domain(), t2.domain(), t3.domain());
}

/// A domain keeps through two holds what it keeps through each.
pub(in crate::partition) proof fn lemma_domain_kept_trans<I: Iommu>(d1: I, d2: I, d3: I)
    requires
        domain_kept(d1, d2),
        domain_kept(d2, d3),
    ensures
        domain_kept(d1, d3),
{
    if d3 != d2 && d2 != d1 {
        d1.lemma_kept_by_trans(&d2, &d3);
        assert forall|i: nat| i < d1.units() implies #[trigger] d3.unit_caps(i) == d1.unit_caps(i)
            && d3.unit_root(i) == d1.unit_root(i) by {
            assert(d2.unit_caps(i) == d1.unit_caps(i));
            assert(d3.unit_caps(i) == d2.unit_caps(i));
        }
    }
}

/// A hide of frame `f`, which keeps the IOMMUs, the tables' links and the drains, keeps the
/// domain: DMA reaches `f` as a stale frame.
pub(in crate::partition) proof fn lemma_domain_hide<I: Iommu>(old: I, new: I, f: nat)
    requires
        same_units(&old, &new),
        old.kept_by(&new),
        new.drains() == old.drains(),
        new.view().dom() == old.view().dom().remove(f),
        new.stale() == old.stale().insert(f),
    ensures
        domain_kept(old, new),
{
    assert(widens(old, new));
}

/// A reveal of frame `f`, which keeps the IOMMUs, the tables' links and the drains, keeps the
/// domain: DMA reaches `f` as a translated frame.
pub(in crate::partition) proof fn lemma_domain_reveal<I: Iommu>(old: I, new: I, f: nat)
    requires
        same_units(&old, &new),
        old.kept_by(&new),
        new.drains() == old.drains(),
        new.view().dom() == old.view().dom().insert(f),
        new.stale() == old.stale().remove(f),
    ensures
        domain_kept(old, new),
{
    assert(widens(old, new));
}

/// A domain call that keeps the IOMMUs, the tables' links, the drains, the translations and the
/// stale frames, such as a fault read or a failed hide or drain, keeps the domain.
pub(in crate::partition) proof fn lemma_domain_same<I: Iommu>(old: I, new: I)
    requires
        same_units(&old, &new),
        old.kept_by(&new),
        new.drains() == old.drains(),
        new.view() == old.view(),
        new.stale() == old.stale(),
    ensures
        domain_kept(old, new),
{
}

/// Partition `p`'s EPT keeps through two holds what it keeps through each.
proof fn lemma_ept_kept_trans<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t3: Partitions<A, S, E, I, V>,
    t2: Partitions<A, S, E, I, V>,
    t1: Partitions<A, S, E, I, V>,
    p: PartitionId,
)
    requires
        t2.ept_kept(t1, p),
        t3.ept_kept(t2, p),
    ensures
        t3.ept_kept(t1, p),
{
    let (h1, h2, h3) = (t1.ept_history(p), t2.ept_history(p), t3.ept_history(p));
    let (rta, max_leaf, max_phys) = (t1.ept_rta(p), t1.ept_max_leaf(p), t1.ept_max_phys(p));
    if h2 != h1 && h3 != h2 {
        lemma_extends(h1, h2, h3, rta, max_leaf, max_phys);
    }
    assert(h1.len() <= h2.len() <= h3.len());
    assert forall|t: nat| t <= t1.generation(p) implies #[trigger] t3.start(p, t) == t1.start(
        p,
        t,
    ) by {
        assert(t3.start(p, t) == t2.start(p, t));
    }
}

/// A step that changed at most the root's EPT, its identity domain and generations, as
/// `table::lemma_discs_root` takes it, keeps `kept`, once it kept the incarnations and the domain
/// and moved a release index only to a memory that the step reached.
pub(in crate::partition) proof fn lemma_kept_root<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>)
    requires
        after.root.ept.root_table() == before.root.ept.root_table(),
        after.root.ept.max_leaf() == before.root.ept.max_leaf(),
        after.root.ept.max_phys() == before.root.ept.max_phys(),
        before.root.ept.history() == after.root.ept.history() || extends(
            before.root.ept.history(),
            after.root.ept.history(),
            (after.root.ept.root_table() * 4096) as u64,
            after.root.ept.max_leaf(),
            after.root.ept.max_phys(),
        ),
        before.generation(ROOT) <= after.generation(ROOT),
        forall|q: PartitionId| #[trigger]
            after.live(q) ==> before.live(q) && after.child(q).space == before.child(q).space
                && after.generation(q) == before.generation(q),
        (after.from == before.from && after.generation(ROOT) == before.generation(ROOT))
            || after.from@ == started(
            before.from@,
            ROOT,
            before.generation(ROOT) + 1,
            after.generation(ROOT),
            (after.root.ept.memories().len() - 1) as nat,
        ),
        after.incarnations == before.incarnations,
        forall|q: PartitionId| #[trigger]
            after.released_at(q) == before.released_at(q) || before.ept_history(q).len() - 1
                <= after.released_at(q),
        domain_kept(before.domain(), after.domain()),
    ensures
        kept(after, before),
{
    assert forall|q: PartitionId| #[trigger] after.same_partition(before, q) implies after.ept_kept(
        before,
        q,
    ) by {
        assert forall|t: nat| t <= before.generation(q) implies #[trigger] after.start(q, t)
            == before.start(q, t) by {}
        assert(after.released_at(q) == before.released_at(q) || before.ept_history(q).len() - 1
            <= after.released_at(q));
    }
}

/// A step that changed at most child `p`'s EPT and generations, as `table::lemma_discs_child`
/// takes it, keeps `kept`, once it kept the incarnations and the domain and moved a release index
/// only to a memory that the step reached.
pub(in crate::partition) proof fn lemma_kept_child<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>, p: PartitionId)
    requires
        before.live(p),
        after.live(p),
        after.child(p).space.root_table() == before.child(p).space.root_table(),
        after.child(p).space.max_phys() == before.child(p).space.max_phys(),
        before.child(p).space.history() == after.child(p).space.history() || extends(
            before.child(p).space.history(),
            after.child(p).space.history(),
            (after.child(p).space.root_table() * 4096) as u64,
            2,
            after.child(p).space.max_phys(),
        ),
        after.root.ept == before.root.ept,
        after.generation(ROOT) == before.generation(ROOT),
        before.generation(p) <= after.generation(p),
        forall|q: PartitionId| #[trigger]
            after.live(q) ==> before.live(q) && (q != p ==> after.generation(q)
                == before.generation(q) && after.child(q).space == before.child(q).space),
        (after.from == before.from && after.generation(p) == before.generation(p)) || after.from@
            == started(
            before.from@,
            p,
            before.generation(p) + 1,
            after.generation(p),
            (after.child(p).space.memories().len() - 1) as nat,
        ),
        after.incarnations == before.incarnations,
        forall|q: PartitionId| #[trigger]
            after.released_at(q) == before.released_at(q) || before.ept_history(q).len() - 1
                <= after.released_at(q),
        domain_kept(before.domain(), after.domain()),
    ensures
        kept(after, before),
{
    assert forall|q: PartitionId| #[trigger] after.same_partition(before, q) implies after.ept_kept(
        before,
        q,
    ) by {
        assert forall|t: nat| t <= before.generation(q) implies #[trigger] after.start(q, t)
            == before.start(q, t) by {}
        assert(after.released_at(q) == before.released_at(q) || before.ept_history(q).len() - 1
            <= after.released_at(q));
    }
}

/// A step that creates child `id`, keeping every other partition's EPT, generation and release,
/// and the domain, keeps `kept`: `id` is a later incarnation of its identifier.
pub(in crate::partition) proof fn lemma_kept_create<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>, id: PartitionId)
    requires
        id != ROOT,
        !before.live(id),
        after.root.ept == before.root.ept,
        after.generation(ROOT) == before.generation(ROOT),
        forall|q: PartitionId| #[trigger]
            after.live(q) ==> q == id || (before.live(q) && after.generation(q)
                == before.generation(q) && after.child(q).space == before.child(q).space),
        forall|q: PartitionId, t: nat|
            q != id ==> #[trigger] (after.from@)(q, t) == (before.from@)(q, t),
        forall|q: PartitionId| q != id ==> #[trigger] after.released_at(q) == before.released_at(q),
        after.incarnations@ == incarnated(before.incarnations@, id),
        domain_kept(before.domain(), after.domain()),
    ensures
        kept(after, before),
{
    assert forall|q: PartitionId| #[trigger] after.same_partition(before, q) implies after.ept_kept(
        before,
        q,
    ) by {
        assert(q != id);
        assert(after.released_at(q) == before.released_at(q));
        assert forall|t: nat| t <= before.generation(q) implies #[trigger] after.start(q, t)
            == before.start(q, t) by {
            assert((after.from@)(q, t) == (before.from@)(q, t));
        }
    }
}

} // verus!
