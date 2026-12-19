// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T4's pool side, with T2's: how the calls keep the pool frames that hold metadata out of reach
//! of what the root's CPUs and devices may still cache (`pool_hidden`).
//!
//! A deposit hides its frame in the root's EPT and identity domain, gives the root the next
//! generation, and leaves the root's invalidation and the drain of the IOTLBs for `end_reps`.
//! Until then, a CPU that runs the root may still read memories of the root's EPT that translate
//! to the frame: those from the one at which the generation that it flushed began. An IOTLB may
//! still cache the frame too. So a rep takes pool frames for metadata only once the root's
//! invalidation is done, and only while no drain is pending. From then on, every CPU that runs
//! the root reads only memories that translate as the root's address space does, which
//! translates no pool frame (`inv_root`).

use hv_shootdown::refinement::{covered, holds, old_or_new};
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::proofs::lemma_root_space_frame;
use hv_spec::state::{FrameState, Platform, State, root_space};
use vstd::prelude::*;

use super::spec::*;
use super::*;
use crate::ports::spec::pool_of;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// T4's pool side, with T2's: pool frame `f`, which holds metadata, is out of reach of the
    /// root's CPUs and devices. A CPU that runs the root flushed it at a generation `t` from
    /// `root_flushed` on, and reads only the memories of the root's EPT from the one at which `t`
    /// began (`covers`): none of them translates to `f`. Neither do the root's address space and
    /// identity domain, and no IOTLB caches `f`.
    pub(super) proof fn lemma_pool_side(&self, s: State, f: Frame, t: nat)
        requires
            self.refines_reps(s),
            inv(s),
            holds_metadata(s.frames, f),
            self.root_flushed() <= t <= s.partitions[ROOT].ept_gen,
        ensures
            forall|k: int, g: Gfn|
                self.start(ROOT, t) <= k < self.root.ept.memories().len()
                    && #[trigger] self.root.ept.memories()[k].contains_key(g)
                    ==> self.root.ept.memories()[k][g].frame != f,
            forall|g: Gfn| #[trigger]
                s.aspace(ROOT).contains_key(g) ==> s.aspace(ROOT)[g].frame != f,
            forall|g: Gfn| #[trigger]
                s.domains[ROOT_DOMAIN].map.contains_key(g) ==> s.domains[ROOT_DOMAIN].map[g].frame
                    != f,
            !self.root.iommu.stale().contains(f),
    {
        let mems = self.root.ept.memories();
        assert forall|k: int, g: Gfn|
            self.start(ROOT, t) <= k < mems.len() && #[trigger] mems[k].contains_key(
                g,
            ) implies mems[k][g].frame != f by {
            assert(self.root_flushed() <= t <= self.generation(ROOT));
        }
    }

    /// The other way: a frame that the root may access holds no metadata, is no child's table,
    /// and isn't quarantined. A frame returns to the root only from the free pool, once no CPU may
    /// still walk it as a table: a withdrawal carries out the pending invalidation first.
    pub(super) proof fn lemma_root_frame_unused(&self, s: State, f: Frame)
        requires
            self.refines_reps(s),
            s.frames.contains_key(f),
            s.frames[f].root_accessible(),
        ensures
            !holds_metadata(s.frames, f),
            !self.quarantine@.contains_key(f),
            forall|p: PartitionId| #[trigger]
                self.live(p) ==> !self.child(p).space.tables().contains(f),
    {
        assert forall|p: PartitionId| #[trigger] self.live(p) implies !self.child(
            p,
        ).space.tables().contains(f) by {
            assert(pool_of(self.frames@, p) == self.metadata(p));
            if self.child(p).space.tables().contains(f) {
                assert(pool_of(self.frames@, p).contains(f));
            }
        }
    }
}

/// The root's address space translates no frame that holds metadata: it's what the EPT's
/// current memory translates (`RootEpt::lemma_current`), which a CPU that flushed the root at its
/// generation may read.
pub(super) proof fn lemma_view_hidden<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t: Partitions<A, S, E, I, V>,
)
    requires
        t.pool_hidden(),
        t.root_covers(),
        t.root.ept.wf(),
    ensures
        forall|g: Gfn| #[trigger]
            t.root.ept.view().contains_key(g) ==> !holds_metadata(
                t.frames@,
                t.root.ept.view()[g].frame,
            ),
{
    t.root.ept.lemma_current();
    let mems = t.root.ept.memories();
    let last = mems.len() - 1;
    assert(t.start(ROOT, t.generation(ROOT)) < mems.len());
    assert forall|g: Gfn| #[trigger] t.root.ept.view().contains_key(g) implies !holds_metadata(
        t.frames@,
        t.root.ept.view()[g].frame,
    ) by {
        assert(mems[last] == t.root.ept.view());
        assert(t.start(ROOT, t.generation(ROOT)) <= last && mems[last].contains_key(g));
    }
}

/// The table at boot hides the pool: the root was flushed at its generation, its EPT has one
/// memory to read from that generation on, the root's space on platform `p`, which maps the frames
/// that the root may access and the frame of all ones, which is reserved, and no IOTLB caches a
/// frame.
pub(super) proof fn lemma_hidden_new<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t: Partitions<A, S, E, I, V>,
    p: Platform,
)
    requires
        t.root.ept.wf(),
        t.root.ept.view() == root_space(t.frames@, p),
        p.ones matches Some(o) ==> t.frames@.contains_key(o) && t.frames@[o] is Reserved,
        t.root.iommu.stale().is_empty(),
        t.root_flushed() == t.generation(ROOT),
        forall|u: nat| #[trigger] t.start(ROOT, u) == t.root.ept.memories().len() - 1,
    ensures
        t.pool_hidden(),
{
    t.root.ept.lemma_current();
    let mems = t.root.ept.memories();
    assert forall|u: nat, k: int, g: Gfn|
        #![trigger t.start(ROOT, u), mems[k].contains_key(g)]
        t.root_flushed() <= u <= t.generation(ROOT) && t.start(ROOT, u) <= k < mems.len()
            && mems[k].contains_key(g) implies !holds_metadata(t.frames@, mems[k][g].frame) by {
        assert(mems[k] == t.root.ept.view());
        lemma_root_space_frame(t.frames@, p, g);
    }
}

/// A table keeps the pool hidden when:
/// - its root keeps its EPT, its generation, and where its generations began;
/// - `root_flushed` doesn't go back, and is the root's generation unless the root's invalidation
///   is pending;
/// - the IOTLBs cache no frame that they didn't (`stale` only shrinks);
/// - no frame holds metadata that didn't before.
pub(super) proof fn lemma_hidden_kept<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
)
    requires
        before.pool_hidden(),
        after.root.ept == before.root.ept,
        after.generation(ROOT) == before.generation(ROOT),
        forall|t: nat| #[trigger] after.start(ROOT, t) == before.start(ROOT, t),
        before.root_flushed() <= after.root_flushed() <= after.generation(ROOT),
        !pends(after.pending, ROOT) ==> after.root_flushed() == after.generation(ROOT),
        forall|f: Frame| #[trigger]
            after.root.iommu.stale().contains(f) ==> before.root.iommu.stale().contains(f),
        forall|f: Frame| #[trigger]
            holds_metadata(after.frames@, f) ==> holds_metadata(before.frames@, f),
    ensures
        after.pool_hidden(),
{
    let mems = after.root.ept.memories();
    assert forall|t: nat, k: int, g: Gfn|
        #![trigger after.start(ROOT, t), mems[k].contains_key(g)]
        after.root_flushed() <= t <= after.generation(ROOT) && after.start(ROOT, t) <= k
            < mems.len() && mems[k].contains_key(g) implies !holds_metadata(
        after.frames@,
        mems[k][g].frame,
    ) by {
        assert(before.start(ROOT, t) == after.start(ROOT, t));
    }
}

/// A rep that takes free pool frames for metadata, once the root's invalidation is done and while
/// no IOTLB caches a frame, keeps the pool hidden. A CPU that runs the root reads only memories of
/// the root's EPT that translate as the root's address space does (`covers`), and that translates
/// only frames that the root may access (`inv_root`), none from the pool.
pub(super) proof fn lemma_taken<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    s: State,
)
    requires
        before.refines_reps(s),
        inv(s),
        before.root_flushed() == before.generation(ROOT),
        after.root.ept == before.root.ept,
        after.root.iommu.stale().is_empty(),
        after.generation(ROOT) == before.generation(ROOT),
        forall|t: nat| #[trigger] after.start(ROOT, t) == before.start(ROOT, t),
        after.root_flushed() == before.root_flushed(),
        after.pending == before.pending,
        forall|f: Frame| #[trigger]
            holds_metadata(after.frames@, f) ==> holds_metadata(before.frames@, f) || (
            before.frames@.contains_key(f) && before.frames@[f] == (FrameState::HvPool {
                user: None,
            })),
    ensures
        after.pool_hidden(),
{
    let now = before.generation(ROOT);
    let mems = before.root.ept.memories();
    let h = before.history@;
    let view = before.root.ept.view();
    assert(covered(mems, before.start(ROOT, now), h, ROOT, now, now));
    assert(h[(ROOT, now)] == view);
    assert(s.aspace(ROOT) == view);
    assert forall|t: nat, k: int, g: Gfn|
        #![trigger after.start(ROOT, t), mems[k].contains_key(g)]
        after.root_flushed() <= t <= after.generation(ROOT) && after.start(ROOT, t) <= k
            < mems.len() && mems[k].contains_key(g) implies !holds_metadata(
        after.frames@,
        mems[k][g].frame,
    ) by {
        assert(before.start(ROOT, t) == after.start(ROOT, t));
        let x = mems[k][g].frame;
        if !holds_metadata(before.frames@, x) && holds_metadata(after.frames@, x) {
            reveal(covered);
            assert(holds(h[(ROOT, now)], g, mems[k][g]));
            assert(view.contains_key(g) && view[g] == mems[k][g]);
            assert(s.frames[g].root_accessible() && x == g);
        }
    }
}

/// A deposit rep that hid root frame `f` in the root's EPT, through memories that translate as its
/// view before or after, put `f` in the free pool, and then gave the root the next generation,
/// whose coverage begins at the EPT's current memory, keeps the pool hidden. The frames that hold
/// metadata are as they were, and the root's view translated none of them.
pub(super) proof fn lemma_hidden_deposited<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>, f: Frame)
    requires
        before.pool_hidden(),
        before.root_covers(),
        before.root.ept.wf(),
        after.root.ept.wf(),
        old_or_new(
            before.root.ept.memories(),
            after.root.ept.memories(),
            before.root.ept.view(),
            after.root.ept.view(),
        ),
        after.root.ept.view() == before.root.ept.view().remove(f),
        before.generation(ROOT) < after.generation(ROOT),
        after.from@ == started(
            before.from@,
            ROOT,
            before.generation(ROOT) + 1,
            after.generation(ROOT),
            (after.root.ept.memories().len() - 1) as nat,
        ),
        after.root_flushed() == before.root_flushed(),
        pends(after.pending, ROOT),
        forall|g: Frame| #[trigger]
            after.root.iommu.stale().contains(g) ==> before.root.iommu.stale().contains(g) || g
                == f,
        after.frames@ == before.frames@.insert(f, FrameState::HvPool { user: None }),
    ensures
        after.pool_hidden(),
{
    lemma_view_hidden(before);
    after.root.ept.lemma_current();
    let m0 = before.root.ept.memories();
    let m1 = after.root.ept.memories();
    let v0 = before.root.ept.view();
    reveal(old_or_new);
    assert forall|t: nat, k: int, g: Gfn|
        #![trigger after.start(ROOT, t), m1[k].contains_key(g)]
        after.root_flushed() <= t <= after.generation(ROOT) && after.start(ROOT, t) <= k < m1.len()
            && m1[k].contains_key(g) implies !holds_metadata(after.frames@, m1[k][g].frame) by {
        let x = m1[k][g].frame;
        if k < m0.len() && t <= before.generation(ROOT) {
            assert(before.start(ROOT, t) == after.start(ROOT, t));
            assert(m1[k] == m0[k]);
            assert(!holds_metadata(before.frames@, x));
        } else if k < m0.len() {
            assert(k == m1.len() - 1);
            assert(m1[k] == after.root.ept.view());
            assert(v0.contains_key(g) && v0[g] == m1[k][g]);
        } else {
            assert(holds(v0, g, m1[k][g]) || holds(after.root.ept.view(), g, m1[k][g]));
            assert(v0.contains_key(g) && v0[g] == m1[k][g]);
        }
    }
}

/// A withdraw rep that returned free pool frame `f` to the root, revealing it in the root's EPT,
/// through memories that translate as its view before or after, keeps the pool hidden: `f` holds
/// no metadata, and the root's view translated no frame that does.
pub(super) proof fn lemma_hidden_withdrawn<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>, f: Frame)
    requires
        before.pool_hidden(),
        before.root_covers(),
        before.root.ept.wf(),
        old_or_new(
            before.root.ept.memories(),
            after.root.ept.memories(),
            before.root.ept.view(),
            after.root.ept.view(),
        ),
        after.root.ept.view() == before.root.ept.view().insert(
            f,
            Mapping { frame: f, perms: Perms::all() },
        ),
        after.generation(ROOT) == before.generation(ROOT),
        forall|t: nat| #[trigger] after.start(ROOT, t) == before.start(ROOT, t),
        after.root_flushed() == before.root_flushed(),
        after.pending == before.pending,
        forall|g: Frame| #[trigger]
            after.root.iommu.stale().contains(g) ==> before.root.iommu.stale().contains(g),
        after.frames@ == before.frames@.insert(f, FrameState::Root),
    ensures
        after.pool_hidden(),
{
    lemma_view_hidden(before);
    let m0 = before.root.ept.memories();
    let m1 = after.root.ept.memories();
    let v0 = before.root.ept.view();
    reveal(old_or_new);
    assert forall|t: nat, k: int, g: Gfn|
        #![trigger after.start(ROOT, t), m1[k].contains_key(g)]
        after.root_flushed() <= t <= after.generation(ROOT) && after.start(ROOT, t) <= k < m1.len()
            && m1[k].contains_key(g) implies !holds_metadata(after.frames@, m1[k][g].frame) by {
        let x = m1[k][g].frame;
        if k < m0.len() {
            assert(before.start(ROOT, t) == after.start(ROOT, t));
            assert(m1[k] == m0[k]);
            assert(!holds_metadata(before.frames@, x));
        } else if g != f {
            assert(holds(v0, g, m1[k][g]) || holds(after.root.ept.view(), g, m1[k][g]));
            assert(v0.contains_key(g) && v0[g] == m1[k][g]);
        } else if holds(v0, g, m1[k][g]) {
            assert(v0.contains_key(g) && v0[g] == m1[k][g]);
        }
    }
}

/// A rep that wrote the root's EPT through memories that translate as its view, which it kept,
/// such as a deposit that hid a frame, failed, and revealed it again, keeps the pool hidden.
pub(super) proof fn lemma_hidden_same<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
)
    requires
        before.pool_hidden(),
        before.root_covers(),
        before.root.ept.wf(),
        old_or_new(
            before.root.ept.memories(),
            after.root.ept.memories(),
            before.root.ept.view(),
            before.root.ept.view(),
        ),
        after.generation(ROOT) == before.generation(ROOT),
        forall|t: nat| #[trigger] after.start(ROOT, t) == before.start(ROOT, t),
        after.root_flushed() == before.root_flushed(),
        after.pending == before.pending,
        forall|g: Frame| #[trigger]
            after.root.iommu.stale().contains(g) ==> before.root.iommu.stale().contains(g),
        forall|g: Frame| #[trigger]
            holds_metadata(after.frames@, g) ==> holds_metadata(before.frames@, g),
    ensures
        after.pool_hidden(),
{
    lemma_view_hidden(before);
    let m0 = before.root.ept.memories();
    let m1 = after.root.ept.memories();
    let v0 = before.root.ept.view();
    reveal(old_or_new);
    assert forall|t: nat, k: int, g: Gfn|
        #![trigger after.start(ROOT, t), m1[k].contains_key(g)]
        after.root_flushed() <= t <= after.generation(ROOT) && after.start(ROOT, t) <= k < m1.len()
            && m1[k].contains_key(g) implies !holds_metadata(after.frames@, m1[k][g].frame) by {
        if k < m0.len() {
            assert(before.start(ROOT, t) == after.start(ROOT, t));
            assert(m1[k] == m0[k]);
        } else {
            assert(holds(v0, g, m1[k][g]));
        }
    }
}

/// A retype of the root's memory, which kept its view, wrote its EPT through memories that
/// translate as it, and left the root flushed at its new generation, whose coverage begins at the
/// EPT's current memory, keeps the pool hidden.
pub(super) proof fn lemma_hidden_retyped<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>)
    requires
        before.pool_hidden(),
        before.root_covers(),
        before.root.ept.wf(),
        after.root.ept.wf(),
        after.root.ept.view() == before.root.ept.view(),
        after.root_flushed() == after.generation(ROOT),
        after.start(ROOT, after.generation(ROOT)) == after.root.ept.memories().len() - 1,
        forall|g: Frame| #[trigger]
            after.root.iommu.stale().contains(g) ==> before.root.iommu.stale().contains(g),
        forall|g: Frame| #[trigger]
            holds_metadata(after.frames@, g) ==> holds_metadata(before.frames@, g),
    ensures
        after.pool_hidden(),
{
    lemma_view_hidden(before);
    after.root.ept.lemma_current();
    let m1 = after.root.ept.memories();
    assert forall|t: nat, k: int, g: Gfn|
        #![trigger after.start(ROOT, t), m1[k].contains_key(g)]
        after.root_flushed() <= t <= after.generation(ROOT) && after.start(ROOT, t) <= k < m1.len()
            && m1[k].contains_key(g) implies !holds_metadata(after.frames@, m1[k][g].frame) by {
        assert(m1[k] == before.root.ept.view());
    }
}

} // verus!
