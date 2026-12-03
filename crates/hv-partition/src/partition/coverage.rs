// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How each call keeps what the CPUs may read of the children's EPTs covered by the generations
//! that they flushed them at (T4, hv-shootdown's `refinement`). A change of a child's address
//! space goes through memories that translate as before or after it (`old_or_new`). A map keeps
//! the child's generation, so the history at that generation grows. An unmap or a change of
//! rights takes a new generation once its writes are done, and coverage of the new generation
//! starts at the current memory, which translates as the address space does
//! (`AddressSpace::lemma_current`).

use hv_shootdown::refinement::proofs::{
    lemma_covered_earlier, lemma_covered_grow, lemma_covered_other, lemma_covered_shrink,
    lemma_covered_start,
};
use hv_shootdown::refinement::{covered, old_or_new};
use hv_spec::prim::*;
use hv_spec::state::State;
use vstd::prelude::*;

use super::spec::*;
use super::*;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// What a CPU that flushed child `p` at generation `t` may have read of `p`'s EPT since is
    /// covered: from the memory at which `t` began, the memories hold only translations that `p`'s
    /// address space held in a generation from `t` to `p`'s current one (T4, hv-shootdown's
    /// `covered`). At `p`'s generation, the history holds `p`'s address space in `s`.
    pub proof fn lemma_covered(&self, s: State, p: PartitionId, t: nat)
        requires
            self.refines_reps(s),
            s.is_child(p),
            t <= s.partitions[p].ept_gen,
        ensures
            0 <= self.start(p, t),
            self.generation(p) == s.partitions[p].ept_gen,
            self.history()[(p, self.generation(p))] == s.aspace(p),
            covered(self.memories(p), self.start(p, t), self.history(), p, t, self.generation(p)),
    {
        assert(s.partitions.contains_key(p) && p != ROOT);
        assert(s.partitions[p] == self.child_view(p));
    }
}

/// A table whose children keep their address spaces and generations, and some of which may go
/// away, keeps the coverage of their EPTs.
pub(super) proof fn lemma_covers_kept<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
)
    requires
        before.covers(),
        forall|p: PartitionId| #[trigger]
            after.live(p) ==> before.live(p) && after.child(p).space == before.child(p).space
                && after.generation(p) == before.generation(p),
        after.history == before.history,
        after.from == before.from,
    ensures
        after.covers(),
{
    assert forall|p: PartitionId, t: nat|
        #![trigger after.start(p, t)]
        after.live(p) && t <= after.generation(p) implies covered(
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
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.history@[(
        q,
        after.generation(q),
    )] == after.child(q).space.view() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId, t: nat|
        #![trigger after.start(q, t)]
        after.live(q) && t <= after.generation(q) implies covered(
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
    after.child(p).space.lemma_current();
    lemma_covered_start(mems, after.history@, p, next, next);
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.history@[(
        q,
        after.generation(q),
    )] == after.child(q).space.view() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId, t: nat|
        #![trigger after.start(q, t)]
        after.live(q) && t <= after.generation(q) implies covered(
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
    after.child(id).space.lemma_current();
    lemma_covered_start(mems, after.history@, id, g, g);
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.history@[(
        q,
        after.generation(q),
    )] == after.child(q).space.view() by {
        if q != id {
            assert(before.live(q));
        }
    }
    assert forall|q: PartitionId, t: nat|
        #![trigger after.start(q, t)]
        after.live(q) && t <= after.generation(q) implies covered(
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

} // verus!
