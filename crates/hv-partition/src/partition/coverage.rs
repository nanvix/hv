// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How each call keeps what the CPUs may read of the partitions' EPTs covered by the generations
//! that they flushed them at (T4, hv-shootdown's `refinement`). A change of an address space goes
//! through memories that translate as before or after it (`old_or_new`). A map keeps the child's
//! generation, so the history at that generation grows. An unmap or a change of rights takes a
//! new generation once its writes are done, and coverage of the new generation starts at the
//! current memory, which translates as the address space does (`AddressSpace::lemma_current`).
//! The root's EPT changes the same way: a withdrawal reveals a frame within the root's
//! generation, a deposit hides one and then takes a new generation, and a retype keeps the
//! translations (`RootEpt::lemma_current`).

use hv_shootdown::refinement::proofs::{
    lemma_covered_earlier, lemma_covered_grow, lemma_covered_other, lemma_covered_shrink,
    lemma_covered_start,
};
use hv_shootdown::refinement::{covered, holds, old_or_new};
use hv_spec::prim::*;
use hv_spec::state::State;
use vstd::prelude::*;

use super::spec::*;
use super::*;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// What a CPU that flushed partition `p`, the root or a child, at generation `t` may have read
    /// of `p`'s EPT since is covered: from the memory at which `t` began, the memories hold only
    /// translations that `p`'s address space held in a generation from `t` to `p`'s current one
    /// (T4, hv-shootdown's `covered`). At `p`'s generation, the history holds `p`'s address space
    /// in `s`.
    pub proof fn lemma_covered(&self, s: State, p: PartitionId, t: nat)
        requires
            self.refines_reps(s),
            s.partitions.contains_key(p),
            t <= s.partitions[p].ept_gen,
        ensures
            0 <= self.start(p, t) < self.memories(p).len(),
            self.generation(p) == s.partitions[p].ept_gen,
            self.history().contains_key((p, self.generation(p))),
            self.history()[(p, self.generation(p))] == s.aspace(p),
            covered(self.memories(p), self.start(p, t), self.history(), p, t, self.generation(p)),
    {
        if p != ROOT {
            assert(s.partitions[p] == self.child_view(p));
        }
    }
}

/// A table whose root and children keep their EPTs and generations, and some of whose children
/// may go away, keeps the coverage of their EPTs.
pub(super) proof fn lemma_covers_kept<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
)
    requires
        before.covers(),
        after.root.ept == before.root.ept,
        after.generation(ROOT) == before.generation(ROOT),
        before.cpus.last() <= after.cpus.last(),
        forall|p: PartitionId| #[trigger]
            after.live(p) ==> before.live(p) && after.child(p).space == before.child(p).space
                && after.generation(p) == before.generation(p),
        after.history == before.history,
        after.from == before.from,
    ensures
        after.covers(),
{
    assert forall|t: nat|
        #![trigger after.start(ROOT, t)]
        t <= after.generation(ROOT) implies after.start(ROOT, t) < after.root.ept.memories().len()
        && covered(
        after.root.ept.memories(),
        after.start(ROOT, t),
        after.history@,
        ROOT,
        t,
        after.generation(ROOT),
    ) by {
        assert(before.start(ROOT, t) == after.start(ROOT, t));
    }
    assert forall|p: PartitionId, t: nat|
        #![trigger after.start(p, t)]
        after.live(p) && t <= after.generation(p) implies after.start(p, t) < after.child(
        p,
    ).space.memories().len() && covered(
        after.child(p).space.memories(),
        after.start(p, t),
        after.history@,
        p,
        t,
        after.generation(p),
    ) by {
        assert(before.start(p, t) == after.start(p, t));
    }
}

/// A rep that changed child `p`'s address space from `before`'s to `after`'s, which holds every
/// translation of the old one, without a new generation, keeps the coverage of the children's
/// EPTs, once the history at `p`'s generation is the new address space.
pub(super) proof fn lemma_covers_grow<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    p: PartitionId,
)
    requires
        before.covers(),
        before.live(p),
        after.live(p),
        old_or_new(
            before.child(p).space.memories(),
            after.child(p).space.memories(),
            before.child(p).space.view(),
            after.child(p).space.view(),
        ),
        before.child(p).space.view().submap_of(after.child(p).space.view()),
        after.root.ept == before.root.ept,
        after.generation(ROOT) == before.generation(ROOT),
        before.cpus.last() <= after.cpus.last(),
        forall|q: PartitionId| #[trigger]
            after.live(q) ==> before.live(q) && after.generation(q) == before.generation(q),
        forall|q: PartitionId|
            q != p && #[trigger] after.live(q) ==> after.child(q).space == before.child(q).space,
        after.history@ == before.history@.insert(
            (p, before.generation(p)),
            after.child(p).space.view(),
        ),
        after.from == before.from,
    ensures
        after.covers(),
{
    let g = before.generation(p);
    let after_view = after.child(p).space.view();
    lemma_grows(
        before.child(p).space.memories(),
        after.child(p).space.memories(),
        before.child(p).space.view(),
        after_view,
    );
    assert forall|t: nat| #[trigger] after.start(ROOT, t) == before.start(ROOT, t) by {}
    lemma_root_other(before, after, p, g, after_view);
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.history@.contains_key(
        (q, after.generation(q)),
    ) && after.history@[(q, after.generation(q))] == after.child(q).space.view() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId, t: nat|
        #![trigger after.start(q, t)]
        after.live(q) && t <= after.generation(q) implies after.start(q, t) < after.child(
        q,
    ).space.memories().len() && covered(
        after.child(q).space.memories(),
        after.start(q, t),
        after.history@,
        q,
        t,
        after.generation(q),
    ) by {
        let from = before.start(q, t);
        assert(before.live(q));
        if q == p {
            lemma_covered_grow(
                before.child(p).space.memories(),
                after.child(p).space.memories(),
                from,
                before.history@,
                p,
                t,
                g,
                after_view,
            );
        } else {
            lemma_covered_other(
                before.child(q).space.memories(),
                from,
                before.history@,
                q,
                t,
                before.generation(q),
                p,
                g,
                after_view,
            );
        }
    }
}

/// A rep that changed child `p`'s address space from `before`'s to `after`'s, and then gave `p`
/// the next generation, keeps the coverage of the children's EPTs, once the history at the new
/// generation is the new address space, and the generations after the old one start at the
/// current memory.
pub(super) proof fn lemma_covers_bump<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    p: PartitionId,
)
    requires
        before.covers(),
        before.live(p),
        after.live(p),
        after.child(p).space.wf(),
        old_or_new(
            before.child(p).space.memories(),
            after.child(p).space.memories(),
            before.child(p).space.view(),
            after.child(p).space.view(),
        ),
        before.generation(p) < after.generation(p),
        after.root.ept == before.root.ept,
        after.generation(ROOT) == before.generation(ROOT),
        before.cpus.last() <= after.cpus.last(),
        forall|q: PartitionId| #[trigger]
            after.live(q) ==> before.live(q) && (q != p ==> after.generation(q)
                == before.generation(q) && after.child(q).space == before.child(q).space),
        after.history@ == before.history@.insert(
            (p, after.generation(p)),
            after.child(p).space.view(),
        ),
        after.from@ == started(
            before.from@,
            p,
            before.generation(p) + 1,
            after.generation(p),
            (after.child(p).space.memories().len() - 1) as nat,
        ),
    ensures
        after.covers(),
{
    let g = before.generation(p);
    let next = after.generation(p);
    let mems = after.child(p).space.memories();
    let after_view = after.child(p).space.view();
    lemma_grows(before.child(p).space.memories(), mems, before.child(p).space.view(), after_view);
    assert forall|t: nat| #[trigger] after.start(ROOT, t) == before.start(ROOT, t) by {}
    lemma_root_other(before, after, p, next, after_view);
    after.child(p).space.lemma_current();
    lemma_covered_start(mems, after.history@, p, next, next);
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.history@.contains_key(
        (q, after.generation(q)),
    ) && after.history@[(q, after.generation(q))] == after.child(q).space.view() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId, t: nat|
        #![trigger after.start(q, t)]
        after.live(q) && t <= after.generation(q) implies after.start(q, t) < after.child(
        q,
    ).space.memories().len() && covered(
        after.child(q).space.memories(),
        after.start(q, t),
        after.history@,
        q,
        t,
        after.generation(q),
    ) by {
        assert(before.live(q));
        if q == p {
            if t <= g {
                assert(after.start(p, t) == before.start(p, t));
                lemma_covered_shrink(
                    before.child(p).space.memories(),
                    mems,
                    before.start(p, t),
                    before.history@,
                    p,
                    t,
                    g,
                    next,
                    after_view,
                );
            } else {
                assert(after.start(p, t) == mems.len() - 1);
                lemma_covered_earlier(mems, mems.len() - 1, after.history@, p, t, next, next);
            }
        } else {
            assert(after.start(q, t) == before.start(q, t));
            lemma_covered_other(
                before.child(q).space.memories(),
                before.start(q, t),
                before.history@,
                q,
                t,
                before.generation(q),
                p,
                next,
                after_view,
            );
        }
    }
}

/// A new child `id`, with a generation and an address space of its own, keeps the coverage of
/// the children's EPTs, once the history at its generation is its address space, and its
/// generations up to that one start at its current memory.
pub(super) proof fn lemma_covers_create<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>, id: PartitionId)
    requires
        before.covers(),
        !before.live(id),
        after.live(id),
        after.child(id).space.wf(),
        after.root.ept == before.root.ept,
        after.generation(ROOT) == before.generation(ROOT),
        before.cpus.last() <= after.cpus.last(),
        forall|q: PartitionId| #[trigger]
            after.live(q) ==> q == id || (before.live(q) && after.generation(q)
                == before.generation(q) && after.child(q).space == before.child(q).space),
        after.history@ == before.history@.insert(
            (id, after.generation(id)),
            after.child(id).space.view(),
        ),
        after.from@ == started(
            before.from@,
            id,
            0,
            after.generation(id),
            (after.child(id).space.memories().len() - 1) as nat,
        ),
    ensures
        after.covers(),
{
    let g = after.generation(id);
    let mems = after.child(id).space.memories();
    assert forall|t: nat| #[trigger] after.start(ROOT, t) == before.start(ROOT, t) by {}
    lemma_root_other(before, after, id, g, after.child(id).space.view());
    after.child(id).space.lemma_current();
    lemma_covered_start(mems, after.history@, id, g, g);
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.history@.contains_key(
        (q, after.generation(q)),
    ) && after.history@[(q, after.generation(q))] == after.child(q).space.view() by {
        if q != id {
            assert(before.live(q));
        }
    }
    assert forall|q: PartitionId, t: nat|
        #![trigger after.start(q, t)]
        after.live(q) && t <= after.generation(q) implies after.start(q, t) < after.child(
        q,
    ).space.memories().len() && covered(
        after.child(q).space.memories(),
        after.start(q, t),
        after.history@,
        q,
        t,
        after.generation(q),
    ) by {
        if q == id {
            assert(after.start(id, t) == mems.len() - 1);
            lemma_covered_earlier(mems, mems.len() - 1, after.history@, id, t, g, g);
        } else {
            assert(before.live(q));
            assert(after.start(q, t) == before.start(q, t));
            lemma_covered_other(
                before.child(q).space.memories(),
                before.start(q, t),
                before.history@,
                q,
                t,
                before.generation(q),
                id,
                g,
                after.child(id).space.view(),
            );
        }
    }
}

/// A change of child `p`'s address space and history, with `p`'s generations starting where they
/// may, keeps the root's coverage, when the root keeps its EPT and generation.
proof fn lemma_root_other<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    p: PartitionId,
    u: nat,
    a: Map<Gfn, Mapping>,
)
    requires
        before.root_covers(),
        p != ROOT,
        after.root.ept == before.root.ept,
        after.generation(ROOT) == before.generation(ROOT),
        before.cpus.last() <= after.cpus.last(),
        after.history@ == before.history@.insert((p, u), a),
        forall|t: nat| #[trigger] after.start(ROOT, t) == before.start(ROOT, t),
    ensures
        after.root_covers(),
{
    let g = before.generation(ROOT);
    assert(after.history@[(ROOT, g)] == before.history@[(ROOT, g)]);
    assert(after.history@.contains_key((ROOT, g)));
    assert forall|t: nat| #![trigger after.start(ROOT, t)] t <= g implies after.start(ROOT, t)
        < after.root.ept.memories().len() && covered(
        after.root.ept.memories(),
        after.start(ROOT, t),
        after.history@,
        ROOT,
        t,
        g,
    ) by {
        assert(after.start(ROOT, t) == before.start(ROOT, t));
        lemma_covered_other(
            before.root.ept.memories(),
            before.start(ROOT, t),
            before.history@,
            ROOT,
            t,
            g,
            p,
            u,
            a,
        );
    }
}

/// Memories that no write extended go from old to new.
pub(super) proof fn lemma_unwritten(
    mems: Seq<Map<Gfn, Mapping>>,
    before: Map<Gfn, Mapping>,
    after: Map<Gfn, Mapping>,
)
    ensures
        old_or_new(mems, mems, before, after),
{
    reveal(old_or_new);
}

/// Memories that go from old to new only grow.
proof fn lemma_grows(
    old: Seq<Map<Gfn, Mapping>>,
    new: Seq<Map<Gfn, Mapping>>,
    before: Map<Gfn, Mapping>,
    after: Map<Gfn, Mapping>,
)
    requires
        old_or_new(old, new, before, after),
    ensures
        old.len() <= new.len(),
{
    reveal(old_or_new);
}

/// The children keep their EPTs, their generations and their coverage, when only the root's EPT
/// and the root's entries of the history and of the generations' starts change.
proof fn lemma_children_kept<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    u: nat,
    a: Map<Gfn, Mapping>,
)
    requires
        before.covers(),
        forall|q: PartitionId| #[trigger]
            after.live(q) ==> before.live(q) && after.child(q).space == before.child(q).space
                && after.generation(q) == before.generation(q),
        after.history@ == before.history@ || after.history@ == before.history@.insert((ROOT, u), a),
        forall|q: PartitionId, t: nat|
            q != ROOT ==> #[trigger] after.start(q, t) == before.start(q, t),
    ensures
        forall|q: PartitionId| #[trigger]
            after.live(q) ==> after.history@.contains_key((q, after.generation(q)))
                && after.history@[(q, after.generation(q))] == after.child(q).space.view(),
        forall|q: PartitionId, t: nat|
            #![trigger after.start(q, t)]
            after.live(q) && t <= after.generation(q) ==> after.start(q, t) < after.child(
                q,
            ).space.memories().len() && covered(
                after.child(q).space.memories(),
                after.start(q, t),
                after.history@,
                q,
                t,
                after.generation(q),
            ),
{
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.history@.contains_key(
        (q, after.generation(q)),
    ) && after.history@[(q, after.generation(q))] == after.child(q).space.view() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId, t: nat|
        #![trigger after.start(q, t)]
        after.live(q) && t <= after.generation(q) implies after.start(q, t) < after.child(
        q,
    ).space.memories().len() && covered(
        after.child(q).space.memories(),
        after.start(q, t),
        after.history@,
        q,
        t,
        after.generation(q),
    ) by {
        assert(before.live(q));
        assert(after.start(q, t) == before.start(q, t));
        if after.history@ != before.history@ {
            lemma_covered_other(
                before.child(q).space.memories(),
                before.start(q, t),
                before.history@,
                q,
                t,
                before.generation(q),
                ROOT,
                u,
                a,
            );
        }
    }
}

/// The table that `new` builds, with no children, covers the root's EPT: the history holds the
/// root's address space at its generation, which starts, as every one before it, at the EPT's
/// current memory.
pub(super) proof fn lemma_covers_new<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t: Partitions<A, S, E, I, V>,
)
    requires
        t.root.ept.wf(),
        t.generation(ROOT) <= t.cpus.last(),
        forall|p: PartitionId| !#[trigger] t.live(p),
        t.history@ == Map::<(PartitionId, nat), Map<Gfn, Mapping>>::empty().insert(
            (ROOT, t.generation(ROOT)),
            t.root.ept.view(),
        ),
        forall|u: nat| #[trigger] t.start(ROOT, u) == t.root.ept.memories().len() - 1,
    ensures
        t.covers(),
{
    let g = t.generation(ROOT);
    let mems = t.root.ept.memories();
    t.root.ept.lemma_current();
    lemma_covered_start(mems, t.history@, ROOT, g, g);
    assert forall|u: nat| #![trigger t.start(ROOT, u)] u <= g implies t.start(ROOT, u) < mems.len()
        && covered(mems, t.start(ROOT, u), t.history@, ROOT, u, g) by {
        lemma_covered_earlier(mems, mems.len() - 1, t.history@, ROOT, u, g, g);
    }
}

/// A rep that went through memories of the root's EPT that translate as its address space, which
/// it left as it was, such as a deposit that hid a frame and failed and revealed it again, keeps
/// the coverage of the EPTs.
pub(super) proof fn lemma_covers_root_same<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>)
    requires
        before.covers(),
        old_or_new(
            before.root.ept.memories(),
            after.root.ept.memories(),
            before.root.ept.view(),
            after.root.ept.view(),
        ),
        after.root.ept.view() == before.root.ept.view(),
        after.generation(ROOT) == before.generation(ROOT),
        before.cpus.last() <= after.cpus.last(),
        forall|q: PartitionId| #[trigger]
            after.live(q) ==> before.live(q) && after.child(q).space == before.child(q).space
                && after.generation(q) == before.generation(q),
        after.history == before.history,
        after.from == before.from,
    ensures
        after.covers(),
{
    let g = before.generation(ROOT);
    let old = before.root.ept.memories();
    let new = after.root.ept.memories();
    let h = before.history@;
    lemma_grows(old, new, before.root.ept.view(), after.root.ept.view());
    assert forall|t: nat| #![trigger after.start(ROOT, t)] t <= g implies after.start(ROOT, t)
        < new.len() && covered(new, after.start(ROOT, t), h, ROOT, t, g) by {
        let from = before.start(ROOT, t);
        assert(after.start(ROOT, t) == from);
        assert(covered(old, from, h, ROOT, t, g));
        reveal(covered);
        reveal(old_or_new);
        assert forall|k: int, gfn: Gfn|
            from <= k < new.len() && #[trigger] new[k].contains_key(gfn) implies exists|u: nat|
            t <= u <= g && #[trigger] holds(h[(ROOT, u)], gfn, new[k][gfn]) by {
            if k < old.len() {
                assert(new[k] == old[k]);
                assert(old[k].contains_key(gfn));
            } else {
                assert(holds(h[(ROOT, g)], gfn, new[k][gfn]));
            }
        }
    }
    lemma_children_kept(before, after, g, after.root.ept.view());
}

/// A withdrawal, which revealed frames in the root's EPT within the root's generation, keeps the
/// coverage of the EPTs, once the history at that generation is the root's new address space.
pub(super) proof fn lemma_covers_root_grow<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>)
    requires
        before.covers(),
        old_or_new(
            before.root.ept.memories(),
            after.root.ept.memories(),
            before.root.ept.view(),
            after.root.ept.view(),
        ),
        before.root.ept.view().submap_of(after.root.ept.view()),
        after.generation(ROOT) == before.generation(ROOT),
        before.cpus.last() <= after.cpus.last(),
        forall|q: PartitionId| #[trigger]
            after.live(q) ==> before.live(q) && after.child(q).space == before.child(q).space
                && after.generation(q) == before.generation(q),
        after.history@ == before.history@.insert(
            (ROOT, before.generation(ROOT)),
            after.root.ept.view(),
        ),
        after.from == before.from,
    ensures
        after.covers(),
{
    let g = before.generation(ROOT);
    let old = before.root.ept.memories();
    let new = after.root.ept.memories();
    let view = after.root.ept.view();
    lemma_grows(old, new, before.root.ept.view(), view);
    assert forall|t: nat| #![trigger after.start(ROOT, t)] t <= g implies after.start(ROOT, t)
        < new.len() && covered(new, after.start(ROOT, t), after.history@, ROOT, t, g) by {
        assert(after.start(ROOT, t) == before.start(ROOT, t));
        lemma_covered_grow(old, new, before.start(ROOT, t), before.history@, ROOT, t, g, view);
    }
    lemma_children_kept(before, after, g, view);
}

/// A rep that changed the root's EPT and then gave the root the next generation, such as a deposit
/// or either half of a retype, keeps the coverage of the EPTs, once the history at the new
/// generation is the root's address space, and the generations after the old one start at the
/// current memory.
pub(super) proof fn lemma_covers_root_bump<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>)
    requires
        before.covers(),
        after.root.ept.wf(),
        old_or_new(
            before.root.ept.memories(),
            after.root.ept.memories(),
            before.root.ept.view(),
            after.root.ept.view(),
        ),
        before.generation(ROOT) < after.generation(ROOT) <= after.cpus.last(),
        forall|q: PartitionId| #[trigger]
            after.live(q) ==> before.live(q) && after.child(q).space == before.child(q).space
                && after.generation(q) == before.generation(q),
        after.history@ == before.history@.insert(
            (ROOT, after.generation(ROOT)),
            after.root.ept.view(),
        ),
        after.from@ == started(
            before.from@,
            ROOT,
            before.generation(ROOT) + 1,
            after.generation(ROOT),
            (after.root.ept.memories().len() - 1) as nat,
        ),
    ensures
        after.covers(),
{
    let g = before.generation(ROOT);
    let next = after.generation(ROOT);
    let old = before.root.ept.memories();
    let mems = after.root.ept.memories();
    let view = after.root.ept.view();
    lemma_grows(old, mems, before.root.ept.view(), view);
    after.root.ept.lemma_current();
    lemma_covered_start(mems, after.history@, ROOT, next, next);
    assert forall|t: nat| #![trigger after.start(ROOT, t)] t <= next implies after.start(ROOT, t)
        < mems.len() && covered(mems, after.start(ROOT, t), after.history@, ROOT, t, next) by {
        if t <= g {
            assert(after.start(ROOT, t) == before.start(ROOT, t));
            lemma_covered_shrink(
                old,
                mems,
                before.start(ROOT, t),
                before.history@,
                ROOT,
                t,
                g,
                next,
                view,
            );
        } else {
            assert(after.start(ROOT, t) == mems.len() - 1);
            lemma_covered_earlier(mems, mems.len() - 1, after.history@, ROOT, t, next, next);
        }
    }
    assert forall|q: PartitionId, t: nat| q != ROOT implies #[trigger] after.start(q, t)
        == before.start(q, t) by {}
    lemma_children_kept(before, after, next, view);
}

} // verus!
