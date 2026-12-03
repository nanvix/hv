// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_mm::frames::spec::used;
use hv_spec::prim::*;
use hv_spec::state::{FrameState, State};
use vstd::prelude::*;

use super::super::spec::{counted, counted_child};
use super::*;
use crate::partition::spec::tsc_offset_of;
use crate::ports::MAX_GFN;
use crate::ports::spec::{large_pages, large_range, pool_of, retabled};

verus! {

/// A change of the children's counts alone, as `count` makes, keeps the table's refinement: the
/// same slots hold children, with the same phases, address spaces, and TSC offsets, and the VP
/// directory is the same.
pub(in crate::partition) proof fn lemma_counted<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>, s: State)
    requires
        before.refines_reps(s),
        after.frames == before.frames,
        after.root == before.root,
        after.cpus == before.cpus,
        after.pending == before.pending,
        after.vps == before.vps,
        after.quarantine == before.quarantine,
        after.history == before.history,
        after.from == before.from,
        after.root_flushed == before.root_flushed,
        after.children@.len() == before.children@.len(),
        forall|q: int|
            0 <= q < before.children@.len() ==> (#[trigger] after.children@[q] is Some
                <==> before.children@[q] is Some),
        forall|q: int|
            0 <= q < before.children@.len() && before.children@[q] is Some ==> {
                &&& (#[trigger] after.children@[q])->0.phase == before.children@[q]->0.phase
                &&& after.children@[q]->0.space == before.children@[q]->0.space
                &&& after.children@[q]->0.tsc_offset == before.children@[q]->0.tsc_offset
            },
    ensures
        after.refines_reps(s),
{
    assert(after.children@[0] is Some <==> before.children@[0] is Some);
    assert forall|q: PartitionId| #[trigger] after.live(q) == before.live(q) by {
        if 0 < q < before.children@.len() {
            assert(after.children@[q as int] is Some <==> before.children@[q as int] is Some);
        }
    }
    assert forall|q: PartitionId| before.live(q) implies {
        &&& (#[trigger] after.child(q)).phase == before.child(q).phase
        &&& after.child(q).space == before.child(q).space
        &&& after.child(q).tsc_offset == before.child(q).tsc_offset
    } by {
        assert(before.children@[q as int] is Some);
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.vps.phase(q) == after.phase(q) by {
        assert(before.vps.phase(q) == before.phase(q));
        assert(after.live(q) == before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(
        q,
    ).space.tables().disjoint(after.vps.metadata(q)) by {
        assert(before.child(q).space.tables().disjoint(before.vps.metadata(q)));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.vps.tsc_offset(q)
        == tsc_offset_of(after.child(q).tsc_offset) by {
        assert(before.vps.tsc_offset(q) == tsc_offset_of(before.child(q).tsc_offset));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
        assert(after.live(q) == before.live(q));
    }
    assert forall|q: PartitionId| #[trigger]
        after.cpus.generation(q) is Some <==> (q == ROOT || after.live(q)) by {
        assert(before.cpus.generation(q) is Some <==> (q == ROOT || before.live(q)));
        assert(after.live(q) == before.live(q));
    }
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] s.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(s.partitions.contains_key(q) <==> before.live(q));
        assert(after.live(q) == before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies s.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
        assert(s.partitions[q] == before.child_view(q));
    }
    crate::partition::proofs::lemma_caches_kept(before, after);
}

/// A child that has its address space's counts maps only guest frames below the address width,
/// and so at most as many.
pub(in crate::partition) proof fn lemma_counts<A: AddressSpace>(c: Child<A>)
    requires
        counted_child(c),
    ensures
        c.mapped == c.space.view().len(),
        c.tables == c.space.tables().len(),
        forall|g: Gfn| #[trigger] c.space.view().contains_key(g) ==> g < MAX_GFN as nat,
        c.space.view().len() <= MAX_GFN as nat,
{
    reveal(counted_child);
    lemma_view_bound(c.space.view());
}

/// An address space that maps only guest frames below the address width maps at most as many.
pub(in crate::partition) proof fn lemma_view_bound(view: Map<Gfn, Mapping>)
    requires
        forall|g: Gfn| #[trigger] view.contains_key(g) ==> g < MAX_GFN as nat,
    ensures
        view.len() <= MAX_GFN as nat,
        MAX_GFN == 0x10_0000_0000,
{
    assert(MAX_GFN == 0x10_0000_0000) by (compute);
    vstd::set_lib::lemma_len_subset(view.dom(), Set::<nat>::range(0, MAX_GFN as nat));
}

/// Slot `i` of `children` takes `c`, a child that has its address space's counts, or nothing:
/// every child still has them.
pub(in crate::partition) proof fn lemma_counted_update<A: AddressSpace>(
    children: Seq<Option<Child<A>>>,
    i: int,
    c: Option<Child<A>>,
)
    requires
        counted(children),
        0 <= i < children.len(),
        c matches Some(x) ==> counted_child(x),
    ensures
        counted(children.update(i, c)),
{
    reveal(counted);
    let after = children.update(i, c);
    assert forall|j: int| 0 <= j < after.len() && #[trigger] after[j] is Some implies counted_child(
        after[j]->0,
    ) by {
        if j != i {
            assert(after[j] == children[j]);
        }
    }
}

/// A child with another's counts and address space, whatever its phase and TSC offset, has them
/// as that one does.
pub(in crate::partition) proof fn lemma_counted_same<A: AddressSpace>(c0: Child<A>, c1: Child<A>)
    requires
        counted_child(c0),
        c1.mapped == c0.mapped,
        c1.tables == c0.tables,
        c1.space == c0.space,
    ensures
        counted_child(c1),
{
    reveal(counted_child);
}

/// A child whose counts are its address space's, which maps only guest frames below the address
/// width.
pub(in crate::partition) proof fn lemma_counted_child<A: AddressSpace>(c: Child<A>)
    requires
        c.mapped == c.space.view().len(),
        c.tables == c.space.tables().len(),
        forall|g: Gfn| #[trigger] c.space.view().contains_key(g) ==> g < MAX_GFN as nat,
    ensures
        counted_child(c),
{
    reveal(counted_child);
}

/// The pool frames that hold metadata, `u0`, once a partition's tables changed from `from` to
/// `to`, which leaves them `u1`: the frames that left its tables, a subset of `u0`, left `u0`, and
/// the frames that joined them, which weren't in `u0`, joined it. Its count moves by as many.
proof fn lemma_used_delta(u0: Set<Frame>, u1: Set<Frame>, from: Set<Frame>, to: Set<Frame>)
    requires
        from <= u0,
        u1 == u0.difference(from.difference(to)).union(to.difference(from)),
        u0.disjoint(to.difference(from)),
    ensures
        u1.len() + from.len() == u0.len() + to.len(),
        from.len() <= u0.len(),
{
    let (gone, added) = (from.difference(to), to.difference(from));
    vstd::set_lib::lemma_len_subset(from, u0);
    assert(u0.intersect(gone) =~= gone);
    assert(from.intersect(gone) =~= gone);
    assert(u0.difference(gone).disjoint(added));
    assert(from.difference(gone).disjoint(added));
    assert(to =~= from.difference(gone).union(added));
    vstd::set_lib::lemma_set_difference_len(u0, gone);
    vstd::set_lib::lemma_set_difference_len(from, gone);
    vstd::set_lib::lemma_set_disjoint_lens(u0.difference(gone), added);
    vstd::set_lib::lemma_set_disjoint_lens(from.difference(gone), added);
}

/// The pool frames that hold metadata once partition `p`'s tables change from `from` to `to`
/// (`retabled`): only `p`'s own frames moved, between its tables and the free pool.
pub(in crate::partition) proof fn lemma_used_retabled(
    before: Map<Frame, FrameState>,
    after: Map<Frame, FrameState>,
    p: PartitionId,
    from: Set<Frame>,
    to: Set<Frame>,
)
    requires
        retabled(before, after, p, from, to),
        from <= pool_of(before, p),
    ensures
        used(after).len() + from.len() == used(before).len() + to.len(),
        from.len() <= used(before).len(),
{
    let (u0, u1) = (used(before), used(after));
    let (gone, added) = (from.difference(to), to.difference(from));
    assert forall|f: Frame| #[trigger]
        u1.contains(f) == u0.difference(gone).union(added).contains(f) by {
        if after.contains_key(f) {
            assert(after[f] == if added.contains(f) {
                FrameState::HvPool { user: Some(p) }
            } else if gone.contains(f) {
                FrameState::HvPool { user: None }
            } else {
                before[f]
            });
        }
        if added.contains(f) {
            assert(before.contains_key(f) && before[f] == (FrameState::HvPool { user: None }));
        }
        if gone.contains(f) {
            assert(pool_of(before, p).contains(f));
        }
    }
    assert(u1 =~= u0.difference(gone).union(added));
    assert(from <= u0) by {
        assert forall|f: Frame| from.contains(f) implies u0.contains(f) by {
            assert(pool_of(before, p).contains(f));
        }
    }
    assert(u0.disjoint(added)) by {
        assert forall|f: Frame| added.contains(f) implies !u0.contains(f) by {
            assert(before[f] == (FrameState::HvPool { user: None }));
        }
    }
    lemma_used_delta(u0, u1, from, to);
}

/// The pool frames that hold metadata once a large unmap rep of partition `p` left frames `after`:
/// the frames `freed`, which `p` shared, are the root's again, and the tables that left `p`'s,
/// from `from` to `to`, are free.
pub(in crate::partition) proof fn lemma_used_unlinked(
    before: Map<Frame, FrameState>,
    after: Map<Frame, FrameState>,
    p: PartitionId,
    from: Set<Frame>,
    to: Set<Frame>,
    freed: Set<Frame>,
)
    requires
        after.dom() == before.dom(),
        forall|h: nat|
            #![trigger after[h]]
            after.contains_key(h) ==> after[h] == if freed.contains(h) {
                FrameState::Root
            } else if from.contains(h) && !to.contains(h) {
                FrameState::HvPool { user: None }
            } else {
                before[h]
            },
        forall|h: nat| #[trigger]
            freed.contains(h) ==> before.contains_key(h) && before[h] == (FrameState::Shared {
                child: p,
            }),
        to <= from,
        from <= pool_of(before, p),
    ensures
        used(after).len() + from.len() == used(before).len() + to.len(),
        from.len() <= used(before).len(),
{
    let (u0, u1) = (used(before), used(after));
    let gone = from.difference(to);
    assert forall|f: Frame| #[trigger]
        u1.contains(f) == u0.difference(gone).union(to.difference(from)).contains(f) by {
        if after.contains_key(f) {
            assert(after[f] == if freed.contains(f) {
                FrameState::Root
            } else if gone.contains(f) {
                FrameState::HvPool { user: None }
            } else {
                before[f]
            });
        }
        if gone.contains(f) {
            assert(pool_of(before, p).contains(f));
        }
    }
    assert(u1 =~= u0.difference(gone).union(to.difference(from)));
    assert(from <= u0) by {
        assert forall|f: Frame| from.contains(f) implies u0.contains(f) by {
            assert(pool_of(before, p).contains(f));
        }
    }
    assert(to.difference(from) =~= Set::empty());
    lemma_used_delta(u0, u1, from, to);
}

/// A child's table count across a change of its tables from `from` to `to`, which `retable`
/// computes from the pool frames that hold metadata before the change, `then`, and after it,
/// `now`: the count of the new tables.
pub(in crate::partition) proof fn lemma_tables_counted(
    before: Map<Frame, FrameState>,
    after: Map<Frame, FrameState>,
    p: PartitionId,
    from: Set<Frame>,
    to: Set<Frame>,
    count: nat,
    now: nat,
    then: nat,
    r: nat,
)
    requires
        retabled(before, after, p, from, to),
        from <= pool_of(before, p),
        count == from.len(),
        then == used(before).len(),
        now == used(after).len(),
        count <= then && then - count <= now ==> r == now - (then - count),
    ensures
        r == to.len(),
{
    lemma_used_retabled(before, after, p, from, to);
}

/// Child `c0`'s map rep of guest frame `g` to `m`, which leaves it `c1`, with its tables retabled
/// from frames `f0` to `f1`, `then` and `now` the pool frames that hold metadata before and after,
/// and `ok` whether it mapped: `c1` has its address space's counts.
pub(in crate::partition) proof fn lemma_counted_map<A: AddressSpace>(
    c0: Child<A>,
    c1: Child<A>,
    f0: Map<Frame, FrameState>,
    f1: Map<Frame, FrameState>,
    p: PartitionId,
    g: Gfn,
    m: Mapping,
    now: nat,
    then: nat,
    ok: bool,
)
    requires
        counted_child(c0),
        retabled(f0, f1, p, c0.space.tables(), c1.space.tables()),
        c0.space.tables() <= pool_of(f0, p),
        then == used(f0).len(),
        now == used(f1).len(),
        c0.tables as nat <= then && then - c0.tables as nat <= now ==> c1.tables as int == now - (
        then - c0.tables as nat),
        ok ==> {
            &&& g < MAX_GFN as nat
            &&& !c0.space.view().contains_key(g)
            &&& c1.space.view() == c0.space.view().insert(g, m)
            &&& c0.mapped as int + 1 <= u64::MAX as int ==> c1.mapped as int == c0.mapped as int + 1
        },
        !ok ==> c1.space.view() == c0.space.view() && c1.mapped == c0.mapped,
    ensures
        counted_child(c1),
{
    reveal(counted_child);
    lemma_tables_counted(
        f0,
        f1,
        p,
        c0.space.tables(),
        c1.space.tables(),
        c0.tables as nat,
        now,
        then,
        c1.tables as nat,
    );
    lemma_view_bound(c0.space.view());
    if ok {
        vstd::set::lemma_set_insert_len(c0.space.view().dom(), g);
    }
}

/// Child `c0`'s map rep of the large page from guest frame `g` on to the frames from `f` on with
/// rights `perms`, which leaves it `c1`, with its tables retabled from frames `f0` to `f1`, `then`
/// and `now` the pool frames that hold metadata before and after, and `ok` whether it mapped: `c1`
/// has its address space's counts.
pub(in crate::partition) proof fn lemma_counted_map_large<A: AddressSpace>(
    c0: Child<A>,
    c1: Child<A>,
    f0: Map<Frame, FrameState>,
    f1: Map<Frame, FrameState>,
    p: PartitionId,
    g: Gfn,
    f: Frame,
    perms: Perms,
    now: nat,
    then: nat,
    ok: bool,
)
    requires
        counted_child(c0),
        retabled(f0, f1, p, c0.space.tables(), c1.space.tables()),
        c0.space.tables() <= pool_of(f0, p),
        then == used(f0).len(),
        now == used(f1).len(),
        c0.tables as nat <= then && then - c0.tables as nat <= now ==> c1.tables as int == now - (
        then - c0.tables as nat),
        ok ==> {
            &&& g + LARGE_PAGE_FRAMES <= MAX_GFN as nat
            &&& forall|x: nat| g <= x < g + LARGE_PAGE_FRAMES ==> !c0.space.view().contains_key(x)
            &&& c1.space.view() == c0.space.view().union_prefer_right(large_pages(g, f, perms))
            &&& c0.mapped as int + LARGE_PAGE_FRAMES <= u64::MAX as int ==> c1.mapped as int
                == c0.mapped as int + LARGE_PAGE_FRAMES
        },
        !ok ==> c1.space.view() == c0.space.view() && c1.mapped == c0.mapped,
    ensures
        counted_child(c1),
{
    reveal(counted_child);
    lemma_tables_counted(
        f0,
        f1,
        p,
        c0.space.tables(),
        c1.space.tables(),
        c0.tables as nat,
        now,
        then,
        c1.tables as nat,
    );
    lemma_view_bound(c0.space.view());
    if ok {
        let (old, pages) = (c0.space.view().dom(), large_range(g));
        assert(c1.space.view().dom() =~= old + pages);
        assert(old.disjoint(pages));
        vstd::set_lib::lemma_set_disjoint_lens(old, pages);
        assert(pages.len() == LARGE_PAGE_FRAMES);
    }
}

/// Child `c0`'s unmap rep of guest frame `g`, which leaves it `c1`, with its tables retabled from
/// frames `f0` to `f1`, `then` and `now` the pool frames that hold metadata before and after:
/// `c1` has its address space's counts. `ok` says whether `g` was mapped.
pub(in crate::partition) proof fn lemma_counted_unmap<A: AddressSpace>(
    c0: Child<A>,
    c1: Child<A>,
    f0: Map<Frame, FrameState>,
    f1: Map<Frame, FrameState>,
    p: PartitionId,
    g: Gfn,
    now: nat,
    then: nat,
    ok: bool,
)
    requires
        counted_child(c0),
        retabled(f0, f1, p, c0.space.tables(), c1.space.tables()),
        c0.space.tables() <= pool_of(f0, p),
        then == used(f0).len(),
        now == used(f1).len(),
        c1.space.view() == c0.space.view().remove(g),
        ok == c0.space.view().contains_key(g),
        ok ==> {
            &&& c0.tables as nat <= then && then - c0.tables as nat <= now ==> c1.tables as int
                == now - (then - c0.tables as nat)
            &&& 1 <= c0.mapped ==> c1.mapped as int == c0.mapped as int - 1
        },
        !ok ==> c1.tables == c0.tables && c1.space.tables() == c0.space.tables() && c1.mapped
            == c0.mapped,
    ensures
        counted_child(c1),
{
    reveal(counted_child);
    if ok {
        lemma_tables_counted(
            f0,
            f1,
            p,
            c0.space.tables(),
            c1.space.tables(),
            c0.tables as nat,
            now,
            then,
            c1.tables as nat,
        );
    }
    vstd::set::lemma_set_remove_len(c0.space.view().dom(), g);
    assert(c1.space.view().dom() == c0.space.view().dom().remove(g));
}

/// A child whose counts and tables stayed, and whose address space maps the same guest frames,
/// as a protect rep leaves it, still has its address space's counts.
pub(in crate::partition) proof fn lemma_counted_kept<A: AddressSpace>(c0: Child<A>, c1: Child<A>)
    requires
        counted_child(c0),
        c1.mapped == c0.mapped,
        c1.tables == c0.tables,
        c1.space.tables() == c0.space.tables(),
        c1.space.view().dom() == c0.space.view().dom(),
    ensures
        counted_child(c1),
{
    reveal(counted_child);
    assert forall|x: Gfn| #[trigger] c1.space.view().contains_key(x) implies x < MAX_GFN as nat by {
        assert(c0.space.view().contains_key(x));
    }
}

/// Child `c0`'s large unmap rep of the large page from guest frame `g` on, which leaves it `c1` and
/// the frames `f1`: the frames `freed`, which it shared, are the root's again, and the tables that
/// left its own are free. `then` and `now` count the pool frames that hold metadata before and
/// after, and `c1`'s mapped count is its address space's: `c1` has its address space's counts.
pub(in crate::partition) proof fn lemma_counted_unmap_large<A: AddressSpace>(
    c0: Child<A>,
    c1: Child<A>,
    f0: Map<Frame, FrameState>,
    f1: Map<Frame, FrameState>,
    p: PartitionId,
    g: Gfn,
    freed: Set<Frame>,
    now: nat,
    then: nat,
)
    requires
        counted_child(c0),
        c1.space.view() == c0.space.view().remove_keys(large_range(g)),
        c1.mapped as int == c1.space.view().len(),
        f1.dom() == f0.dom(),
        forall|h: nat|
            #![trigger f1[h]]
            f1.contains_key(h) ==> f1[h] == if freed.contains(h) {
                FrameState::Root
            } else if c0.space.tables().contains(h) && !c1.space.tables().contains(h) {
                FrameState::HvPool { user: None }
            } else {
                f0[h]
            },
        forall|h: nat| #[trigger]
            freed.contains(h) ==> f0.contains_key(h) && f0[h] == (FrameState::Shared { child: p }),
        c1.space.tables() <= c0.space.tables(),
        c0.space.tables() <= pool_of(f0, p),
        then == used(f0).len(),
        now == used(f1).len(),
        c0.tables as nat <= then && then - c0.tables as nat <= now ==> c1.tables as int == now - (
        then - c0.tables as nat),
    ensures
        counted_child(c1),
{
    reveal(counted_child);
    lemma_used_unlinked(f0, f1, p, c0.space.tables(), c1.space.tables(), freed);
    assert forall|x: Gfn| #[trigger] c1.space.view().contains_key(x) implies x < MAX_GFN as nat by {
        assert(c0.space.view().contains_key(x));
    }
}

} // verus!
