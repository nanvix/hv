// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The partition table's side of `cpu`'s per-CPU model (T4's O1 and O2): what its lemmas take of
//! each partition's EPT, kept by every call.
//!
//! Each partition's raw EPT history is disciplined from the memory at which each of its
//! generations began, one of its memories (`discs`). So a CPU whose pair is `(p, t)` reads only
//! well-formed entries of p's EPT from there on (`lemma_walks`), and hv's changes since keep what
//! it cached (`lemma_cpu_call`'s `disciplined`). The ports give each call's discipline from its
//! first memory on, and the current memory's (`lemma_history`): hv-paging's
//! `lemma_disciplined_concat` composes them.

use hv_paging::ept::Ept;
use hv_paging::ept::cache::walks_ok;
use hv_paging::format::Format;
use hv_paging::table::proofs::lemma_disciplined_concat;
use hv_paging::table::spec::{disciplined, dropped, step_ok};
use hv_spec::prim::*;
use vstd::prelude::*;

use super::super::spec::started;
use super::*;

verus! {

/// History `h2` extends `h1` through changes that keep what hardware that walks the tables relies
/// on: it's disciplined, as tables of format `F` from `root`, from `h1`'s last memory on. Each call
/// of the ports ensures it.
pub open spec fn extends<F: Format>(
    h1: Seq<Map<u64, Seq<u64>>>,
    h2: Seq<Map<u64, Seq<u64>>>,
    root: u64,
    max_leaf: nat,
    max_phys: u64,
) -> bool {
    &&& h1.len() <= h2.len()
    &&& forall|k: int| 0 <= k < h1.len() ==> #[trigger] h2[k] == h1[k]
    &&& disciplined::<F>(h2, h1.len() - 1, root, 4, max_leaf, max_phys)
}

/// No change of history `h`, from a memory that's at least both `n` and `s` on, drops a table of
/// format `F` from `root` (hv-paging's `dropped`).
pub open spec fn undropped<F: Format>(
    h: Seq<Map<u64, Seq<u64>>>,
    root: u64,
    n: int,
    s: int,
) -> bool {
    forall|k: int, t: u64|
        n <= k < h.len() - 1 && s <= k ==> !#[trigger] dropped::<F>(h, k, root, 4, t)
}

/// Extensions compose.
pub proof fn lemma_extends<F: Format>(
    h1: Seq<Map<u64, Seq<u64>>>,
    h2: Seq<Map<u64, Seq<u64>>>,
    h3: Seq<Map<u64, Seq<u64>>>,
    root: u64,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        extends::<F>(h1, h2, root, max_leaf, max_phys),
        extends::<F>(h2, h3, root, max_leaf, max_phys),
    ensures
        extends::<F>(h1, h3, root, max_leaf, max_phys),
{
    lemma_disciplined_concat::<F>(h2, h1.len() - 1, h3, root, 4, max_leaf, max_phys);
    assert forall|k: int| 0 <= k < h1.len() implies #[trigger] h3[k] == h1[k] by {
        assert(h3[k] == h2[k]);
    }
}

/// A history `h2` that keeps `h1`'s memories, and whose changes from `h1`'s last memory on, from
/// `s2` on, drop nothing, drops nothing from `n` and `s2` on, if `h1` drops nothing from `n` and
/// `s` on: `s2` is `s`, or it's at least `h1`'s last memory.
pub proof fn lemma_undropped_concat<F: Format>(
    h1: Seq<Map<u64, Seq<u64>>>,
    h2: Seq<Map<u64, Seq<u64>>>,
    root: u64,
    n: int,
    s: int,
    s2: int,
)
    requires
        0 <= s2,
        h1.len() <= h2.len(),
        forall|k: int| 0 <= k < h1.len() ==> #[trigger] h2[k] == h1[k],
        undropped::<F>(h1, root, n, s),
        undropped::<F>(h2, root, h1.len() - 1, s2),
        s2 == s || h1.len() - 1 <= s2,
    ensures
        undropped::<F>(h2, root, n, s2),
{
    assert forall|k: int, t: u64| n <= k < h2.len() - 1 && s2 <= k implies !#[trigger] dropped::<F>(
        h2,
        k,
        root,
        4,
        t,
    ) by {
        if k < h1.len() - 1 {
            // The change from memory k is h1's.
            assert(h2[k] == h1[k]);
            assert(h2[k + 1] == h1[k + 1]);
            assert(!dropped::<F>(h1, k, root, 4, t));
        }
    }
}

/// A history that's disciplined from `s` keeps it from `s` on through an extension.
proof fn lemma_disciplined_kept<F: Format>(
    h1: Seq<Map<u64, Seq<u64>>>,
    h2: Seq<Map<u64, Seq<u64>>>,
    s: int,
    root: u64,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        disciplined::<F>(h1, s, root, 4, max_leaf, max_phys),
        extends::<F>(h1, h2, root, max_leaf, max_phys),
    ensures
        disciplined::<F>(h2, s, root, 4, max_leaf, max_phys),
{
    lemma_disciplined_concat::<F>(h1, s, h2, root, 4, max_leaf, max_phys);
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// The address of partition `p`'s EPT root table, where its walks start.
    pub open(super) spec fn ept_rta(&self, p: PartitionId) -> u64 {
        if p == ROOT {
            (self.root.ept.root_table() * 4096) as u64
        } else {
            (self.child(p).space.root_table() * 4096) as u64
        }
    }

    /// The largest page level that partition `p`'s EPT maps with one entry: 2 MiB for a child.
    pub open(super) spec fn ept_max_leaf(&self, p: PartitionId) -> nat {
        if p == ROOT {
            self.root.ept.max_leaf()
        } else {
            2
        }
    }

    /// The bound below which partition `p`'s EPT tables and pages lie.
    pub open(super) spec fn ept_max_phys(&self, p: PartitionId) -> u64 {
        if p == ROOT {
            self.root.ept.max_phys()
        } else {
            self.child(p).space.max_phys()
        }
    }

    /// Partition `p`'s raw EPT history is disciplined from memory `s` on, in its format: the root
    /// port's for the root, the address-space port's for a child.
    pub open(super) spec fn ept_disciplined(&self, p: PartitionId, s: int) -> bool {
        let (h, rta, ml, mp) = (
            self.ept_history(p),
            self.ept_rta(p),
            self.ept_max_leaf(p),
            self.ept_max_phys(p),
        );
        if p == ROOT {
            disciplined::<E::F>(h, s, rta, 4, ml, mp)
        } else {
            disciplined::<A::F>(h, s, rta, 4, ml, mp)
        }
    }

    /// History `h2` extends `h1` (`extends`) in partition `p`'s format.
    pub(in crate::partition) open spec fn ept_extends(
        &self,
        p: PartitionId,
        h1: Seq<Map<u64, Seq<u64>>>,
        h2: Seq<Map<u64, Seq<u64>>>,
        root: u64,
        max_leaf: nat,
        max_phys: u64,
    ) -> bool {
        if p == ROOT {
            extends::<E::F>(h1, h2, root, max_leaf, max_phys)
        } else {
            extends::<A::F>(h1, h2, root, max_leaf, max_phys)
        }
    }

    /// No change of history `h` from a memory that's at least both `n` and `s` drops a table
    /// (`undropped`), in partition `p`'s format.
    pub(in crate::partition) open spec fn ept_undropped(
        &self,
        p: PartitionId,
        h: Seq<Map<u64, Seq<u64>>>,
        root: u64,
        n: int,
        s: int,
    ) -> bool {
        if p == ROOT {
            undropped::<E::F>(h, root, n, s)
        } else {
            undropped::<A::F>(h, root, n, s)
        }
    }

    /// Each partition's raw EPT history is disciplined from the memory at which each of its
    /// generations began, which is one of its memories.
    pub open(super) spec fn discs(&self) -> bool {
        forall|p: PartitionId, t: nat|
            #![trigger self.start(p, t)]
            self.ept_partition(p) && t <= self.generation(p) ==> {
                &&& 0 <= self.start(p, t) < self.ept_history(p).len()
                &&& self.ept_disciplined(p, self.start(p, t))
            }
    }
}

// What hardware's EPT walks read: the run loop's side, which stays EPT's until the cache model
// covers NPT (docs/architecture/svm-events-and-paging.md, "The partition table over the format").
impl<A: AddressSpace<F = Ept>, S: Shootdown, E: RootEpt<F = Ept>, I: Iommu, V: Vps> Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    /// Hardware that walks partition `p`'s EPT from the memory at which its generation `t` began
    /// reads only well-formed entries of tables in each memory, from the root that `eptp` locates.
    pub proof fn lemma_walks(&self, p: PartitionId, t: nat, eptp: u64)
        requires
            self.discs(),
            self.ept_partition(p),
            t <= self.generation(p),
            eptrta(eptp) == self.ept_rta(p),
        ensures
            0 <= self.start(p, t) < self.ept_history(p).len(),
            forall|k: int|
                self.start(p, t) <= k < self.ept_history(p).len() ==> #[trigger] walks_ok(
                    self.ept_history(p)[k],
                    eptp,
                    self.ept_max_leaf(p),
                    self.ept_max_phys(p),
                ),
    {
        let h = self.ept_history(p);
        let s = self.start(p, t);
        assert(self.ept_disciplined(p, s));
        reveal(disciplined);
        assert forall|k: int| s <= k < h.len() implies #[trigger] walks_ok(
            h[k],
            eptp,
            self.ept_max_leaf(p),
            self.ept_max_phys(p),
        ) by {
            if k > s {
                assert(step_ok::<Ept>(
                    h,
                    k - 1,
                    self.ept_rta(p),
                    4,
                    self.ept_max_leaf(p),
                    self.ept_max_phys(p),
                ));
                reveal(step_ok);
                assert(h[(k - 1) + 1] == h[k]);
            }
        }
    }
}

/// A table whose root and children keep their EPTs, generations and starts, some children going
/// away, keeps `discs`.
pub(in crate::partition) proof fn lemma_discs_kept<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>)
    requires
        before.discs(),
        after.root.ept == before.root.ept,
        after.generation(ROOT) == before.generation(ROOT),
        forall|p: PartitionId| #[trigger]
            after.live(p) ==> before.live(p) && after.child(p).space == before.child(p).space
                && after.generation(p) == before.generation(p),
        after.from == before.from,
    ensures
        after.discs(),
{
    assert forall|p: PartitionId, t: nat|
        #![trigger after.start(p, t)]
        after.ept_partition(p) && t <= after.generation(p) implies 0 <= after.start(p, t)
        < after.ept_history(p).len() && after.ept_disciplined(p, after.start(p, t)) by {
        assert(before.start(p, t) == after.start(p, t));
    }
}

/// A rep that changed child `p`'s EPT, through changes that keep what hardware relies on, and
/// may then have given `p` the next generations, which start at its current memory, keeps
/// `discs`.
pub(in crate::partition) proof fn lemma_discs_child<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>, p: PartitionId)
    requires
        before.discs(),
        before.live(p),
        after.live(p),
        after.child(p).space.wf(),
        after.child(p).space.root_table() == before.child(p).space.root_table(),
        after.child(p).space.max_phys() == before.child(p).space.max_phys(),
        before.child(p).space.history() == after.child(p).space.history() || extends::<A::F>(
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
    ensures
        after.discs(),
{
    let h1 = before.child(p).space.history();
    let h2 = after.child(p).space.history();
    after.child(p).space.lemma_history();
    after.child(p).space.lemma_current();
    assert(extends::<A::F>(h1, h2, after.ept_rta(p), 2, after.child(p).space.max_phys()));
    assert forall|q: PartitionId, t: nat|
        #![trigger after.start(q, t)]
        after.ept_partition(q) && t <= after.generation(q) implies 0 <= after.start(q, t)
        < after.ept_history(q).len() && after.ept_disciplined(q, after.start(q, t)) by {
        if q != p {
            assert(before.start(q, t) == after.start(q, t));
        } else if t <= before.generation(p) {
            let s = before.start(p, t);
            assert(after.start(p, t) == s);
            assert(before.ept_disciplined(p, s));
            lemma_disciplined_kept::<A::F>(
                h1,
                h2,
                s,
                after.ept_rta(p),
                2,
                after.child(p).space.max_phys(),
            );
        } else {
            assert(after.start(p, t) == h2.len() - 1);
        }
    }
}

/// A rep that changed the root's EPT, through changes that keep what hardware relies on, and may
/// then have given the root the next generations, which start at its current memory, keeps
/// `discs`.
pub(in crate::partition) proof fn lemma_discs_root<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>)
    requires
        before.discs(),
        after.root.ept.wf(),
        after.root.ept.root_table() == before.root.ept.root_table(),
        after.root.ept.max_leaf() == before.root.ept.max_leaf(),
        after.root.ept.max_phys() == before.root.ept.max_phys(),
        before.root.ept.history() == after.root.ept.history() || extends::<E::F>(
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
    ensures
        after.discs(),
{
    let h1 = before.root.ept.history();
    let h2 = after.root.ept.history();
    after.root.ept.lemma_history();
    after.root.ept.lemma_current();
    assert(extends::<E::F>(
        h1,
        h2,
        after.ept_rta(ROOT),
        after.root.ept.max_leaf(),
        after.root.ept.max_phys(),
    ));
    assert forall|q: PartitionId, t: nat|
        #![trigger after.start(q, t)]
        after.ept_partition(q) && t <= after.generation(q) implies 0 <= after.start(q, t)
        < after.ept_history(q).len() && after.ept_disciplined(q, after.start(q, t)) by {
        if q != ROOT {
            assert(before.start(q, t) == after.start(q, t));
        } else if t <= before.generation(ROOT) {
            let s = before.start(ROOT, t);
            assert(after.start(ROOT, t) == s);
            assert(before.ept_disciplined(ROOT, s));
            lemma_disciplined_kept::<E::F>(
                h1,
                h2,
                s,
                after.ept_rta(ROOT),
                after.root.ept.max_leaf(),
                after.root.ept.max_phys(),
            );
        } else {
            assert(after.start(ROOT, t) == h2.len() - 1);
        }
    }
}

/// A new child `id`, whose generations up to its own start at its EPT's current memory, keeps
/// `discs`.
pub(in crate::partition) proof fn lemma_discs_create<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>, id: PartitionId)
    requires
        before.discs(),
        id != ROOT,
        !before.live(id),
        after.live(id),
        after.child(id).space.wf(),
        after.root.ept == before.root.ept,
        after.generation(ROOT) == before.generation(ROOT),
        forall|q: PartitionId| #[trigger]
            after.live(q) ==> q == id || (before.live(q) && after.generation(q)
                == before.generation(q) && after.child(q).space == before.child(q).space),
        after.from@ == started(
            before.from@,
            id,
            0,
            after.generation(id),
            (after.child(id).space.memories().len() - 1) as nat,
        ),
    ensures
        after.discs(),
{
    after.child(id).space.lemma_history();
    after.child(id).space.lemma_current();
    assert forall|q: PartitionId, t: nat|
        #![trigger after.start(q, t)]
        after.ept_partition(q) && t <= after.generation(q) implies 0 <= after.start(q, t)
        < after.ept_history(q).len() && after.ept_disciplined(q, after.start(q, t)) by {
        if q != id {
            assert(before.start(q, t) == after.start(q, t));
        }
    }
}

/// The table that `new` builds, with no children, keeps `discs`: the root's generations start at
/// its EPT's current memory.
pub(in crate::partition) proof fn lemma_discs_new<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(t: Partitions<A, S, E, I, V>)
    requires
        t.root.ept.wf(),
        forall|p: PartitionId| !#[trigger] t.live(p),
        forall|u: nat| #[trigger] t.start(ROOT, u) == t.root.ept.memories().len() - 1,
    ensures
        t.discs(),
{
    t.root.ept.lemma_history();
    t.root.ept.lemma_current();
}

} // verus!
