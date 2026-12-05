// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The tables that hv's changes drop from an EPT join the quarantine (T4's O1): `lemma_cpu_call`
//! takes, of each change of a partition's EPT, that every table that it drops is in `dead`.
//!
//! The quarantine holds every table that a partition's changes dropped since hv last released the
//! partition's quarantined tables (`drops`):
//! - An unmap drops only tables that it unlinks. A walk of the memory before the drop visits the
//!   table, so that memory holds it (`lemma_visits_dom`). The unmap's memories only lose frames
//!   (`shrinking`), so it was one of the EPT's tables before the unmap (`lemma_tables`). The change
//!   after the drop gives it up (`step_ok`), so the unmap's last memory, which holds exactly the
//!   EPT's tables after it, doesn't hold it. The quarantine takes, with the partition, every frame
//!   that left its tables (`unlink`).
//! - A change of rights only loses frames too, and keeps the tables, so it drops nothing.
//! - Maps, and every change of the root's EPT, only gain frames, so they drop nothing
//!   (`lemma_no_drop`).
//! - A release takes the partition's frames out of the quarantine. From then on, the invariant
//!   counts only the partition's later changes (`released`).
//! - A new partition's changes count from its EPT's current memory on.
//! - A call that keeps every EPT, the releases and every quarantined frame keeps it.

use hv_paging::format::Format;
use hv_paging::table::proofs::{
    lemma_growing_concat, lemma_no_drop, lemma_shrinking, lemma_visits_dom,
};
use hv_paging::table::spec::{disciplined, dropped, growing, shrinking, step_ok, visits, walk_wf};
use hv_spec::prim::*;
use vstd::prelude::*;

use super::super::spec::{pended, released, unlink};
use super::table::{extends, lemma_extends};
use super::*;
use crate::ports::spec::pool_of;

verus! {

/// Every table that a change of history `h`, from memory `r` on, drops from the walks of format
/// `F` from `root` is in `dead`.
pub open spec fn drops_in<F: Format>(
    h: Seq<Map<u64, Seq<u64>>>,
    root: u64,
    r: int,
    dead: Set<u64>,
) -> bool {
    forall|k: int, t: u64|
        #![trigger dropped::<F>(h, k, root, 4, t)]
        r <= k < h.len() - 1 && dropped::<F>(h, k, root, 4, t) ==> dead.contains(t)
}

/// A history's drops stay in `dead2` if they were in `dead`, which `dead2` includes.
proof fn lemma_drops_in_wider<F: Format>(
    h: Seq<Map<u64, Seq<u64>>>,
    root: u64,
    r: int,
    dead: Set<u64>,
    dead2: Set<u64>,
)
    requires
        drops_in::<F>(h, root, r, dead),
        dead <= dead2,
    ensures
        drops_in::<F>(h, root, r, dead2),
{
}

/// The drops of a history `h2` that extends `h1` through memories that only gain frames, from
/// `h1`'s last memory on, are `h1`'s: such changes drop nothing (`lemma_no_drop`).
proof fn lemma_drops_in_grown<F: Format>(
    h1: Seq<Map<u64, Seq<u64>>>,
    h2: Seq<Map<u64, Seq<u64>>>,
    root: u64,
    r: int,
    dead: Set<u64>,
    dead2: Set<u64>,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        drops_in::<F>(h1, root, r, dead),
        dead <= dead2,
        0 <= r,
        h2 == h1 || {
            &&& extends::<F>(h1, h2, root, max_leaf, max_phys)
            &&& growing(h2, h1.len() - 1)
        },
    ensures
        drops_in::<F>(h2, root, r, dead2),
{
    let n = h1.len() - 1;
    if h2 != h1 {
        assert forall|k: int, t: u64|
            #![trigger dropped::<F>(h2, k, root, 4, t)]
            r <= k < h2.len() - 1 && dropped::<F>(h2, k, root, 4, t) implies dead2.contains(t) by {
            if k < n {
                assert(h2[k] == h1[k]);
                assert(h2[k + 1] == h1[k + 1]);
                assert(dropped::<F>(h1, k, root, 4, t));
            } else {
                let va = choose|va: u64| #[trigger] visits::<F>(h2[k], root, 4, va, t);
                lemma_no_drop::<F>(h2, n, root, 4, max_leaf, max_phys, k, va, t);
            }
        }
    }
}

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
        &&& self.ept_drops_in(
            p,
            self.ept_history(p),
            self.ept_rta(p),
            self.released_at(p),
            self.dead()(p),
        )
    }

    /// History `h`'s drops from memory `r` on are in `dead` (`drops_in`), in partition `p`'s
    /// format: the root port's for the root, the address-space port's for a child.
    pub open(super) spec fn ept_drops_in(
        &self,
        p: PartitionId,
        h: Seq<Map<u64, Seq<u64>>>,
        root: u64,
        r: int,
        dead: Set<u64>,
    ) -> bool {
        if p == ROOT {
            drops_in::<E::F>(h, root, r, dead)
        } else {
            drops_in::<A::F>(h, root, r, dead)
        }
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
    let (h, rta, r) = (after.ept_history(p), after.ept_rta(p), after.released_at(p));
    lemma_dead_kept(before, after, p);
    if p == ROOT {
        lemma_drops_in_wider::<E::F>(h, rta, r, before.dead()(p), after.dead()(p));
    } else {
        lemma_drops_in_wider::<A::F>(h, rta, r, before.dead()(p), after.dead()(p));
    }
}

/// Partition `p`'s frames that `before` quarantined, `after` quarantines too, so the tables that
/// it holds dead for `p` are a part of what `after` holds dead for `p`.
proof fn lemma_dead_kept<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    p: PartitionId,
)
    requires
        keeps_quarantined(before, after, p),
    ensures
        before.dead()(p) <= after.dead()(p),
{
    assert forall|t: u64| #[trigger] before.dead()(p).contains(t) implies after.dead()(p).contains(
        t,
    ) by {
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

/// Partition `p`'s drops stay quarantined through changes of its EPT whose memories only gain
/// frames, from its memory `n` on: they drop nothing (`lemma_no_drop`).
proof fn lemma_drops_grown<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    p: PartitionId,
)
    requires
        before.drops_of(p),
        after.ept_rta(p) == before.ept_rta(p),
        after.released_at(p) == before.released_at(p),
        keeps_quarantined(before, after, p),
        after.ept_history(p) == before.ept_history(p) || {
            &&& after.ept_extends(
                p,
                before.ept_history(p),
                after.ept_history(p),
                after.ept_rta(p),
                after.ept_max_leaf(p),
                after.ept_max_phys(p),
            )
            &&& growing(after.ept_history(p), before.ept_history(p).len() - 1)
        },
    ensures
        after.drops_of(p),
{
    let (h1, h2) = (before.ept_history(p), after.ept_history(p));
    let (rta, r) = (after.ept_rta(p), after.released_at(p));
    let (ml, mp) = (after.ept_max_leaf(p), after.ept_max_phys(p));
    lemma_dead_kept(before, after, p);
    if p == ROOT {
        lemma_drops_in_grown::<E::F>(h1, h2, rta, r, before.dead()(p), after.dead()(p), ml, mp);
    } else {
        lemma_drops_in_grown::<A::F>(h1, h2, rta, r, before.dead()(p), after.dead()(p), ml, mp);
    }
}

/// Child `p`'s drops stay quarantined through changes of its EPT whose memories only lose frames,
/// from its memory `n` on, once the quarantine took, with `p`, every frame that left p's tables.
#[verifier::spinoff_prover]
proof fn lemma_drops_shrunk<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    p: PartitionId,
)
    requires
        before.drops_of(p),
        p != ROOT,
        before.live(p),
        after.live(p),
        before.child(p).space.wf(),
        after.child(p).space.wf(),
        after.ept_rta(p) == before.ept_rta(p),
        after.released_at(p) == before.released_at(p),
        keeps_quarantined(before, after, p),
        forall|f: Frame|
            before.child(p).space.tables().contains(f) && !after.child(p).space.tables().contains(f)
                ==> #[trigger] after.quarantine@.contains_key(f) && after.quarantine@[f] == p,
        after.ept_history(p) == before.ept_history(p) || {
            &&& extends::<A::F>(
                before.ept_history(p),
                after.ept_history(p),
                after.ept_rta(p),
                2,
                after.child(p).space.max_phys(),
            )
            &&& shrinking(after.ept_history(p), before.ept_history(p).len() - 1)
        },
    ensures
        after.drops_of(p),
{
    let h1 = before.ept_history(p);
    let h2 = after.ept_history(p);
    let rta = after.ept_rta(p);
    let mp = after.child(p).space.max_phys();
    let n = h1.len() - 1;
    before.child(p).space.lemma_tables();
    after.child(p).space.lemma_tables();
    if h2 == h1 {
        lemma_drops_same(before, after, p);
    } else {
        assert forall|k: int, t: u64|
            #![trigger dropped::<A::F>(h2, k, rta, 4, t)]
            after.released_at(p) <= k < h2.len() - 1 && dropped::<A::F>(
                h2,
                k,
                rta,
                4,
                t,
            ) implies after.dead()(p).contains(t) by {
            if k < n {
                assert(h2[k] == h1[k]);
                assert(h2[k + 1] == h1[k + 1]);
                assert(dropped::<A::F>(h1, k, rta, 4, t));
                assert(before.dead()(p).contains(t));
                assert(before.quarantine@.contains_key((t / 4096) as nat));
            } else {
                let va = choose|va: u64| #[trigger] visits::<A::F>(h2[k], rta, 4, va, t);
                // The walk of memory `k` reads well-formed entries, so its tables are in it.
                reveal(disciplined);
                if k > n {
                    assert(step_ok::<A::F>(h2, k - 1, rta, 4, 2, mp));
                    reveal(step_ok);
                    assert(h2[(k - 1) + 1] == h2[k]);
                }
                assert(walk_wf::<A::F>(h2[k], rta, 4, va, 2, mp));
                lemma_visits_dom::<A::F>(h2[k], rta, 4, va, t, 2, mp);
                // The unmap's memories only lose frames, so the table was one of p's before.
                lemma_shrinking(h2, n, n, k);
                assert(h2[n] == h1[n]);
                assert(h1[n] == h1.last());
                let f = (t / 4096) as nat;
                assert(before.child(p).space.tables().contains(f));
                // The change after the drop gave it up, so p's last memory doesn't hold it.
                assert(step_ok::<A::F>(h2, k, rta, 4, 2, mp));
                reveal(step_ok);
                assert(h2[k + 2] == h2[k + 1].remove(t));
                lemma_shrinking(h2, n, k + 2, h2.len() - 1);
                assert(!h2.last().contains_key(t));
                assert(!after.child(p).space.tables().contains(f));
                assert(after.quarantine@.contains_key(f));
                assert(after.quarantine@[f] == p);
                assert(t == (f * 4096) as u64);
            }
        }
    }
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

/// A rep that changed child `p`'s EPT through memories that only lose frames, an unmap or a
/// change of rights, keeps the drops quarantined once the quarantine took, with `p`, the frames
/// that left p's tables, or kept them as they were.
pub(in crate::partition) proof fn lemma_drops_child<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>, p: PartitionId)
    requires
        before.drops(),
        before.quarantines(),
        before.wf(),
        before.live(p),
        after.live(p),
        after.child(p).space.wf(),
        after.child(p).space.root_table() == before.child(p).space.root_table(),
        after.child(p).space.max_phys() == before.child(p).space.max_phys(),
        before.child(p).space.history() == after.child(p).space.history() || {
            &&& extends::<A::F>(
                before.child(p).space.history(),
                after.child(p).space.history(),
                (after.child(p).space.root_table() * 4096) as u64,
                2,
                after.child(p).space.max_phys(),
            )
            &&& shrinking(after.child(p).space.history(), before.child(p).space.history().len() - 1)
        },
        after.root.ept == before.root.ept,
        forall|q: PartitionId| #[trigger]
            after.live(q) ==> before.live(q) && (q != p ==> after.child(q).space == before.child(
                q,
            ).space),
        after.released == before.released,
        after.quarantine@ == unlink(
            before.quarantine@,
            p,
            before.child(p).space.tables(),
            after.child(p).space.tables(),
        ) || (after.quarantine == before.quarantine && after.child(p).space.tables()
            == before.child(p).space.tables()),
    ensures
        after.drops(),
{
    let from = before.child(p).space.tables();
    let to = after.child(p).space.tables();
    // The quarantined frames are free, so none of them is one of p's tables.
    assert forall|f: Frame| #[trigger] before.quarantine@.contains_key(f) implies !from.contains(
        f,
    ) by {
        if from.contains(f) {
            assert(pool_of(before.frames@, p).contains(f));
        }
    }
    assert forall|f: Frame| #[trigger]
        before.quarantine@.contains_key(f) implies after.quarantine@.contains_key(f)
        && after.quarantine@[f] == before.quarantine@[f] by {
        assert(!from.contains(f));
    }
    assert forall|q: PartitionId| #[trigger] after.ept_partition(q) implies after.drops_of(q) by {
        assert(before.ept_partition(q));
        if q == p {
            lemma_drops_shrunk(before, after, p);
        } else {
            lemma_drops_same(before, after, q);
        }
    }
}

/// A map rep that changed child `p`'s EPT through memories that only gain frames keeps the drops
/// quarantined, with the quarantine as it was.
pub(in crate::partition) proof fn lemma_drops_map<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>, p: PartitionId)
    requires
        before.drops(),
        before.live(p),
        after.live(p),
        after.child(p).space.root_table() == before.child(p).space.root_table(),
        after.child(p).space.max_phys() == before.child(p).space.max_phys(),
        before.child(p).space.history() == after.child(p).space.history() || {
            &&& extends::<A::F>(
                before.child(p).space.history(),
                after.child(p).space.history(),
                (after.child(p).space.root_table() * 4096) as u64,
                2,
                after.child(p).space.max_phys(),
            )
            &&& growing(after.child(p).space.history(), before.child(p).space.history().len() - 1)
        },
        after.root.ept == before.root.ept,
        forall|q: PartitionId| #[trigger]
            after.live(q) ==> before.live(q) && (q != p ==> after.child(q).space == before.child(
                q,
            ).space),
        after.released == before.released,
        after.quarantine == before.quarantine,
    ensures
        after.drops(),
{
    assert forall|q: PartitionId| #[trigger] after.ept_partition(q) implies after.drops_of(q) by {
        assert(before.ept_partition(q));
        if q == p {
            lemma_drops_grown(before, after, p);
        } else {
            lemma_drops_same(before, after, q);
        }
    }
}

/// A rep that changed the root's EPT through memories that only gain frames keeps the drops
/// quarantined, with the quarantine keeping every frame that it held.
pub(in crate::partition) proof fn lemma_drops_root<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>)
    requires
        before.drops(),
        after.root.ept.root_table() == before.root.ept.root_table(),
        after.root.ept.max_leaf() == before.root.ept.max_leaf(),
        after.root.ept.max_phys() == before.root.ept.max_phys(),
        before.root.ept.history() == after.root.ept.history() || {
            &&& extends::<E::F>(
                before.root.ept.history(),
                after.root.ept.history(),
                (after.root.ept.root_table() * 4096) as u64,
                after.root.ept.max_leaf(),
                after.root.ept.max_phys(),
            )
            &&& growing(after.root.ept.history(), before.root.ept.history().len() - 1)
        },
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
        if q == ROOT {
            lemma_drops_grown(before, after, ROOT);
        } else {
            lemma_drops_same(before, after, q);
        }
    }
}

/// A rep that hid a frame in the root's EPT, from `before` to `hidden`, and then revealed it
/// again, to `after`, keeps the drops quarantined: both changes' memories only gain frames.
pub(in crate::partition) proof fn lemma_drops_root_twice<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(
    before: Partitions<A, S, E, I, V>,
    hidden: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
)
    requires
        before.drops(),
        hidden.root.ept.root_table() == before.root.ept.root_table(),
        hidden.root.ept.max_leaf() == before.root.ept.max_leaf(),
        hidden.root.ept.max_phys() == before.root.ept.max_phys(),
        after.root.ept.root_table() == before.root.ept.root_table(),
        after.root.ept.max_leaf() == before.root.ept.max_leaf(),
        after.root.ept.max_phys() == before.root.ept.max_phys(),
        extends::<E::F>(
            before.root.ept.history(),
            hidden.root.ept.history(),
            (before.root.ept.root_table() * 4096) as u64,
            before.root.ept.max_leaf(),
            before.root.ept.max_phys(),
        ),
        growing(hidden.root.ept.history(), before.root.ept.history().len() - 1),
        extends::<E::F>(
            hidden.root.ept.history(),
            after.root.ept.history(),
            (before.root.ept.root_table() * 4096) as u64,
            before.root.ept.max_leaf(),
            before.root.ept.max_phys(),
        ),
        growing(after.root.ept.history(), hidden.root.ept.history().len() - 1),
        forall|q: PartitionId| #[trigger]
            after.live(q) ==> before.live(q) && after.child(q).space == before.child(q).space,
        after.released == before.released,
        forall|f: Frame| #[trigger]
            before.quarantine@.contains_key(f) ==> after.quarantine@.contains_key(f)
                && after.quarantine@[f] == before.quarantine@[f],
    ensures
        after.drops(),
{
    let h1 = before.root.ept.history();
    let h2 = hidden.root.ept.history();
    let h3 = after.root.ept.history();
    let rta = (before.root.ept.root_table() * 4096) as u64;
    lemma_extends::<E::F>(h1, h2, h3, rta, before.root.ept.max_leaf(), before.root.ept.max_phys());
    lemma_growing_concat(h2, h1.len() - 1, h3);
    lemma_drops_root(before, after);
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
