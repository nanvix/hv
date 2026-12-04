// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The tables that hv's changes drop from an EPT join the quarantine (T4's O1): `lemma_cpu_call`
//! takes, of each change of a partition's EPT, that every table that it drops is in `dead`.
//!
//! The quarantine holds every table that a partition's changes dropped since hv last released the
//! partition's quarantined tables (`drops`):
//! - A release takes the partition's frames out of the quarantine. From then on, the invariant
//!   counts only the partition's later changes (`released`).
//! - A new partition's changes count from its EPT's current memory on.
//! - A call that keeps every EPT, the releases and every quarantined frame keeps it.

use hv_paging::ept::cache::dropped;
use hv_spec::prim::*;
use vstd::prelude::*;

use super::super::spec::{pended, released};
use super::*;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// The memory of partition `p`'s EPT that was current when hv last released the tables that
    /// p's changes dropped.
    pub(in crate::partition) open spec fn released_at(&self, p: PartitionId) -> int {
        (self.released@)(p) as int
    }

    /// The releases once hv released partition `q`'s quarantined tables: from then on, it counts
    /// q's changes from its EPT's current memory on.
    pub(in crate::partition) open spec fn releasing(&self, q: PartitionId) -> spec_fn(
        PartitionId,
    ) -> nat {
        |r: PartitionId|
            if r == q {
                (self.ept_history(q).len() - 1) as nat
            } else {
                (self.released@)(r)
            }
    }

    /// Partition `p`'s changes since its last release dropped only tables that are quarantined
    /// with it.
    pub open(super) spec fn drops_of(&self, p: PartitionId) -> bool {
        &&& 0 <= self.released_at(p) < self.ept_history(p).len()
        &&& forall|k: int, t: u64|
            #![trigger dropped(self.ept_history(p), k, self.ept_rta(p), t)]
            self.released_at(p) <= k < self.ept_history(p).len() - 1 && dropped(
                self.ept_history(p),
                k,
                self.ept_rta(p),
                t,
            ) ==> self.dead()(p).contains(t)
    }

    /// Every partition's changes since its last release dropped only tables that are quarantined
    /// with it.
    pub open(super) spec fn drops(&self) -> bool {
        forall|p: PartitionId| #[trigger] self.ept_partition(p) ==> self.drops_of(p)
    }
}

/// Partition `p`'s frames that `before` quarantined, `after` quarantines too.
pub(in crate::partition) open spec fn keeps_quarantined<A, S, E, I, V>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    p: PartitionId,
) -> bool {
    forall|f: Frame| #[trigger]
        before.quarantine@.contains_key(f) && before.quarantine@[f] == p
            ==> after.quarantine@.contains_key(f) && after.quarantine@[f] == p
}

/// Partition `p`'s drops stay quarantined while its EPT and its release stay, and its quarantined
/// frames stay quarantined.
proof fn lemma_drops_same<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    p: PartitionId,
)
    requires
        before.drops_of(p),
        after.ept_history(p) == before.ept_history(p),
        after.ept_rta(p) == before.ept_rta(p),
        after.released_at(p) == before.released_at(p),
        keeps_quarantined(before, after, p),
    ensures
        after.drops_of(p),
{
    let h = after.ept_history(p);
    let rta = after.ept_rta(p);
    assert forall|k: int, t: u64|
        #![trigger dropped(h, k, rta, t)]
        after.released_at(p) <= k < h.len() - 1 && dropped(h, k, rta, t) implies after.dead()(
        p,
    ).contains(t) by {
        assert(before.dead()(p).contains(t));
        assert(before.quarantine@.contains_key((t / 4096) as nat));
    }
}

/// Partition `p`'s drops stay quarantined once hv released them, at its EPT's current memory.
proof fn lemma_drops_reset<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    after: Partitions<A, S, E, I, V>,
    p: PartitionId,
)
    requires
        0 < after.ept_history(p).len(),
        after.released_at(p) == after.ept_history(p).len() - 1,
    ensures
        after.drops_of(p),
{
}

/// A table whose partitions with EPTs keep them, with their releases, and whose quarantine keeps
/// every frame that it held, with its partition, keeps the drops quarantined. Some children may
/// go away.
pub(in crate::partition) proof fn lemma_drops_kept<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>)
    requires
        before.drops(),
        after.root.ept == before.root.ept,
        forall|q: PartitionId| #[trigger]
            after.live(q) ==> before.live(q) && after.child(q).space == before.child(q).space,
        after.released == before.released,
        forall|f: Frame| #[trigger]
            before.quarantine@.contains_key(f) ==> after.quarantine@.contains_key(f)
                && after.quarantine@[f] == before.quarantine@[f],
    ensures
        after.drops(),
{
    assert forall|q: PartitionId| #[trigger] after.ept_partition(q) implies after.drops_of(q) by {
        assert(before.ept_partition(q));
        lemma_drops_same(before, after, q);
    }
}

/// hv's release of the pending partition's quarantined tables, if any, keeps the drops
/// quarantined: from then on, the partition's changes count from its EPT's current memory on.
pub(in crate::partition) proof fn lemma_drops_finished<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>)
    requires
        before.drops(),
        after.root == before.root,
        after.children == before.children,
        after.quarantine@ == match before.pending {
            Some(p) => released(before.quarantine@, p as nat),
            None => before.quarantine@,
        },
        after.released@ == match before.pending {
            Some(p) => before.releasing(p as nat),
            None => before.released@,
        },
    ensures
        after.drops(),
{
    assert forall|q: PartitionId| #[trigger] after.ept_partition(q) implies after.drops_of(q) by {
        assert(before.ept_partition(q));
        assert(after.ept_history(q) == before.ept_history(q));
        if before.pending is Some && q == before.pending->0 as nat {
            lemma_drops_reset(after, q);
        } else {
            lemma_drops_same(before, after, q);
        }
    }
}

/// `pend`'s release of the pending partition's quarantined tables, when it leaves another
/// partition's invalidation pending, keeps the drops quarantined.
pub(in crate::partition) proof fn lemma_drops_pended<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>, p: u16)
    requires
        before.drops(),
        after.root == before.root,
        after.children == before.children,
        after.quarantine@ == pended(before.quarantine@, before.pending, p),
        after.released@ == match before.pending {
            Some(q) => if q != p {
                before.releasing(q as nat)
            } else {
                before.released@
            },
            None => before.released@,
        },
    ensures
        after.drops(),
{
    assert forall|q: PartitionId| #[trigger] after.ept_partition(q) implies after.drops_of(q) by {
        assert(before.ept_partition(q));
        assert(after.ept_history(q) == before.ept_history(q));
        if before.pending is Some && before.pending->0 != p && q == before.pending->0 as nat {
            lemma_drops_reset(after, q);
        } else {
            lemma_drops_same(before, after, q);
        }
    }
}

/// A new child `id`, whose changes count from its EPT's current memory on, keeps the drops
/// quarantined.
pub(in crate::partition) proof fn lemma_drops_create<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>, id: PartitionId)
    requires
        before.drops(),
        after.live(id),
        after.child(id).space.wf(),
        after.root.ept == before.root.ept,
        forall|q: PartitionId| #[trigger]
            after.live(q) ==> q == id || (before.live(q) && after.child(q).space == before.child(
                q,
            ).space),
        forall|q: PartitionId| #[trigger]
            after.released_at(q) == if q == id {
                after.ept_history(id).len() - 1
            } else {
                before.released_at(q)
            },
        after.quarantine == before.quarantine,
    ensures
        after.drops(),
{
    after.child(id).space.lemma_tables();
    assert(after.released_at(id) == after.ept_history(id).len() - 1);
    assert forall|q: PartitionId| #[trigger] after.ept_partition(q) implies after.drops_of(q) by {
        if q == id {
            lemma_drops_reset(after, id);
        } else {
            assert(before.ept_partition(q));
            assert(after.released_at(q) == before.released_at(q));
            lemma_drops_same(before, after, q);
        }
    }
}

/// The table that `new` builds, with no children, keeps the drops quarantined: the root's
/// changes count from its EPT's current memory on.
pub(in crate::partition) proof fn lemma_drops_new<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(t: Partitions<A, S, E, I, V>)
    requires
        t.root.ept.wf(),
        forall|p: PartitionId| !#[trigger] t.live(p),
        t.released_at(ROOT) == t.root.ept.memories().len() - 1,
    ensures
        t.drops(),
{
    t.root.ept.lemma_current();
    assert forall|q: PartitionId| #[trigger] t.ept_partition(q) implies t.drops_of(q) by {
        lemma_drops_reset(t, ROOT);
    }
}

} // verus!
