// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The per-CPU side of O1 and O2: what a CPU really caches stays what its processor's cache model
//! (`hv_paging::cache::CacheModel`, any backend's) allows for each of its live pairs (`cpu_ok`),
//! through each step that changes it. The pointers `eptp` name the partitions' roots.
//! - The CPU's own steps: its processor's fills and evictions (`lemma_cpu_fill`,
//!   `lemma_cpu_evict`), and its protocol steps, which publish a partition, read its generation,
//!   flush it, enter it, and purge (`lemma_cpu_publish`, `lemma_cpu_check`, `lemma_cpu_flush`,
//!   `lemma_cpu_enter`, `lemma_cpu_empty`).
//! - The table's steps: hv's changes to an EPT (`lemma_cpu_call`), a new generation or partition
//!   (`lemma_cpu_kept`), and the release of a table that an unmap dropped, once every CPU that may
//!   use it flushed after the unmap (`lemma_cpu_release`).
//!
//! A CPU's pair `(p, t)` is live while it may still use what the pair stands for: the pair is
//! current, or the CPU runs `p`, or it has read a generation of `p` that the pair isn't behind,
//! so it enters `p` without a flush. A CPU whose pair is stale flushes `p` before it runs `p`
//! again, so an unmap's wait, which doesn't wait for it, may release the tables that the pair
//! stands for meanwhile.
//!
//! A CPU caches only mappings under the roots of partitions that it holds pairs of
//! (`tags_paired`). A new partition's root comes from the pool, and no CPU holds a pair of the
//! new partition, so the partition starts with nothing cached under its root
//! (`lemma_unpaired`).

use hv_hwspec::addr::PhysMem;
use hv_paging::cache::{CacheModel, walks_ok};
use hv_paging::table::spec::{agrees, disciplined, dropped, unvisited};
use hv_shootdown::protocol::{Local, Phase};
use hv_spec::prim::*;
use vstd::prelude::*;

use super::*;

verus! {

/// Whether cache `tlb` holds nothing under the root that pointer `ptr` names.
pub open spec fn tlb_clean<C: CacheModel>(tlb: C::State, ptr: u64) -> bool {
    C::tagged(tlb, |r: u64| r != C::root(ptr))
}

/// Whether a CPU whose protocol state is `l` may still use what its pair `(p, t)` stands for,
/// with `gens` the partitions' generations (see the module's documentation).
pub open spec fn live_pair(l: Local, gens: Map<nat, nat>, p: nat, t: nat) -> bool {
    t == gens[p] || match l.phase {
        Phase::Inside { p: q } => q == p,
        Phase::Checked { p: q, g } => q == p && g <= t,
        _ => false,
    }
}

/// Whether a CPU whose protocol state is `l` holds a pair of a partition whose root, as the
/// pointers `eptp` name it, is `root`.
pub open spec fn paired<C: CacheModel>(
    l: Local,
    eptp: spec_fn(PartitionId) -> u64,
    root: u64,
) -> bool {
    exists|p: PartitionId, t: nat| #[trigger] l.tlb.contains((p, t)) && C::root(eptp(p)) == root
}

/// Whether everything in cache `tlb` is under the root of a partition that the CPU, whose
/// protocol state is `l`, holds a pair of. The CPU fills only while it runs a partition, which it
/// holds a pair of. It drops a partition's pairs only by flushing the partition or by a purge, and
/// either one drops what the cache holds under the partition's root. So the cache holds nothing
/// under a frame that's the root of no such partition, such as a new partition's root, which
/// comes from the pool (`lemma_unpaired`).
pub open spec fn tags_paired<C: CacheModel>(
    l: Local,
    tlb: C::State,
    eptp: spec_fn(PartitionId) -> u64,
) -> bool {
    C::tagged(tlb, |r: u64| paired::<C>(l, eptp, r))
}

/// A CPU whose cache's tags are paired caches nothing under the root of partition `p` when no
/// partition that it holds a pair of has that root.
pub proof fn lemma_unpaired<C: CacheModel>(
    l: Local,
    tlb: C::State,
    eptp: spec_fn(PartitionId) -> u64,
    p: PartitionId,
)
    requires
        tags_paired::<C>(l, tlb, eptp),
        forall|q: PartitionId, t: nat| #[trigger]
            l.tlb.contains((q, t)) ==> C::root(eptp(q)) != C::root(eptp(p)),
    ensures
        tlb_clean::<C>(tlb, eptp(p)),
{
    assert forall|r: u64| #[trigger] paired::<C>(l, eptp, r) implies r != C::root(eptp(p)) by {
        let (q, t) = choose|q: PartitionId, t: nat| #[trigger]
            l.tlb.contains((q, t)) && C::root(eptp(q)) == r;
        assert(l.tlb.contains((q, t)));
    }
    C::lemma_tagged_more(tlb, |r: u64| paired::<C>(l, eptp, r), |r: u64| r != C::root(eptp(p)));
}

/// A CPU that holds at least the pairs of `l` keeps the cache's tags paired.
pub(super) proof fn lemma_paired_more<C: CacheModel>(
    l: Local,
    l2: Local,
    tlb: C::State,
    eptp: spec_fn(PartitionId) -> u64,
)
    requires
        tags_paired::<C>(l, tlb, eptp),
        l.tlb <= l2.tlb,
    ensures
        tags_paired::<C>(l2, tlb, eptp),
{
    assert forall|r: u64| #[trigger] paired::<C>(l, eptp, r) implies paired::<C>(l2, eptp, r) by {
        let (q, t) = choose|q: PartitionId, t: nat| #[trigger]
            l.tlb.contains((q, t)) && C::root(eptp(q)) == r;
        assert(l2.tlb.contains((q, t)));
    }
    C::lemma_tagged_more(tlb, |r: u64| paired::<C>(l, eptp, r), |r: u64| paired::<C>(l2, eptp, r));
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// A cache that holds nothing is what the model allows, whatever the CPU's pairs: at boot, and
    /// after a purge, which flushes every root.
    pub proof fn lemma_cpu_empty<C: CacheModel>(
        &self,
        l: Local,
        gens: Map<nat, nat>,
        tlb: C::State,
        dead: spec_fn(PartitionId) -> Set<u64>,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
    )
        requires
            C::tagged(tlb, |r: u64| false),
        ensures
            self.cpu_ok::<C>(l, gens, tlb, dead, caps, eptp),
    {
        assert forall|p: PartitionId| #[trigger] tlb_clean::<C>(tlb, eptp(p)) by {
            C::lemma_tagged_more(tlb, |r: u64| false, |r: u64| r != C::root(eptp(p)));
        }
        assert forall|p: PartitionId, t: nat| #[trigger]
            l.tlb.contains((p, t)) && live_pair(l, gens, p, t) implies C::ok(
            tlb,
            self.ept_history(p),
            self.ept_history(p).len() - 1,
            self.start(p, t),
            dead(p),
            caps,
            eptp(p),
        ) by {
            assert(tlb_clean::<C>(tlb, eptp(p)));
            C::lemma_ok_clean(
                tlb,
                self.ept_history(p),
                self.ept_history(p).len() - 1,
                self.start(p, t),
                dead(p),
                caps,
                eptp(p),
            );
        }
        C::lemma_tagged_more(tlb, |r: u64| false, |r: u64| paired::<C>(l, eptp, r));
    }

    /// A step that keeps only what the cache held, under every root, keeps `cpu_ok`.
    proof fn lemma_cpu_shrink<C: CacheModel>(
        &self,
        l: Local,
        gens: Map<nat, nat>,
        tlb: C::State,
        tlb2: C::State,
        dead: spec_fn(PartitionId) -> Set<u64>,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
    )
        requires
            self.cpu_ok::<C>(l, gens, tlb, dead, caps, eptp),
            forall|r: u64| #[trigger] C::within(tlb2, tlb, r),
            forall|tags: spec_fn(u64) -> bool|
                C::tagged(tlb, tags) ==> #[trigger] C::tagged(tlb2, tags),
        ensures
            self.cpu_ok::<C>(l, gens, tlb2, dead, caps, eptp),
    {
        assert forall|p: PartitionId, t: nat| #[trigger]
            l.tlb.contains((p, t)) && live_pair(l, gens, p, t) implies C::ok(
            tlb2,
            self.ept_history(p),
            self.ept_history(p).len() - 1,
            self.start(p, t),
            dead(p),
            caps,
            eptp(p),
        ) by {
            C::lemma_ok_within(
                tlb,
                tlb2,
                self.ept_history(p),
                self.ept_history(p).len() - 1,
                self.start(p, t),
                dead(p),
                caps,
                eptp(p),
            );
        }
        assert forall|p: PartitionId| #[trigger]
            l.clean(p) && self.ept_partition(p) implies tlb_clean::<C>(tlb2, eptp(p)) by {
            assert(tlb_clean::<C>(tlb, eptp(p)));
        }
        assert(tags_paired::<C>(l, tlb, eptp));
    }

    /// Evictions, and the processor's invalidations, only remove mappings, so they keep `cpu_ok`.
    pub proof fn lemma_cpu_evict<C: CacheModel>(
        &self,
        l: Local,
        gens: Map<nat, nat>,
        tlb: C::State,
        tlb2: C::State,
        dead: spec_fn(PartitionId) -> Set<u64>,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
    )
        requires
            self.cpu_ok::<C>(l, gens, tlb, dead, caps, eptp),
            C::evicts(tlb, tlb2),
        ensures
            self.cpu_ok::<C>(l, gens, tlb2, dead, caps, eptp),
    {
        C::lemma_evict(tlb, tlb2);
        self.lemma_cpu_shrink::<C>(l, gens, tlb, tlb2, dead, caps, eptp);
    }

    /// The CPU's flush of partition `p` at generation `g`, of the root that p's pointer names,
    /// drops its pairs for `p` and leaves nothing under that root.
    pub proof fn lemma_cpu_flush<C: CacheModel>(
        &self,
        l: Local,
        gens: Map<nat, nat>,
        tlb: C::State,
        tlb2: C::State,
        p: PartitionId,
        g: nat,
        dead: spec_fn(PartitionId) -> Set<u64>,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
    )
        requires
            self.cpu_ok::<C>(l, gens, tlb, dead, caps, eptp),
            C::flushes(tlb, tlb2, eptp(p)),
        ensures
            self.cpu_ok::<C>(l.flush(p, g), gens, tlb2, dead, caps, eptp),
    {
        assert(tags_paired::<C>(l, tlb, eptp));
        C::lemma_flush(tlb, tlb2, eptp(p), |r: u64| paired::<C>(l, eptp, r));
        self.lemma_cpu_shrink::<C>(l, gens, tlb, tlb2, dead, caps, eptp);
        let l2 = l.flush(p, g);
        assert forall|q: PartitionId, t: nat| #[trigger]
            l2.tlb.contains((q, t)) && live_pair(l2, gens, q, t) implies C::ok(
            tlb2,
            self.ept_history(q),
            self.ept_history(q).len() - 1,
            self.start(q, t),
            dead(q),
            caps,
            eptp(q),
        ) by {
            assert(l.tlb.contains((q, t)));
        }
        assert(tlb_clean::<C>(tlb2, eptp(p)));
        assert forall|q: PartitionId| #[trigger]
            l2.clean(q) && self.ept_partition(q) implies tlb_clean::<C>(tlb2, eptp(q)) by {
            if q != p {
                assert forall|t: nat| !#[trigger] l.tlb.contains((q, t)) by {
                    assert(!l2.tlb.contains((q, t)));
                }
                assert(l.clean(q));
            }
        }
        // The flush leaves nothing under p's root, so what's left is under another partition's,
        // whose pairs the flush keeps.
        let tags = |r: u64| paired::<C>(l, eptp, r);
        let others = |r: u64| r != C::root(eptp(p));
        C::lemma_tagged_and(tlb2, tags, others);
        assert forall|r: u64| #[trigger] tags(r) && others(r) implies paired::<C>(l2, eptp, r) by {
            let (q, t) = choose|q: PartitionId, t: nat| #[trigger]
                l.tlb.contains((q, t)) && C::root(eptp(q)) == r;
            assert(l2.tlb.contains((q, t)));
        }
        C::lemma_tagged_more(
            tlb2,
            |r: u64| tags(r) && others(r),
            |r: u64| paired::<C>(l2, eptp, r),
        );
    }

    /// The CPU publishes that it dispatches partition `q`: its live pairs are now only its current
    /// ones.
    pub proof fn lemma_cpu_publish<C: CacheModel>(
        &self,
        l: Local,
        gens: Map<nat, nat>,
        tlb: C::State,
        q: nat,
        dead: spec_fn(PartitionId) -> Set<u64>,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
    )
        requires
            self.cpu_ok::<C>(l, gens, tlb, dead, caps, eptp),
        ensures
            self.cpu_ok::<C>(
                Local { phase: Phase::Published { p: q }, ..l },
                gens,
                tlb,
                dead,
                caps,
                eptp,
            ),
    {
        let l2 = Local { phase: Phase::Published { p: q }, ..l };
        lemma_paired_more::<C>(l, l2, tlb, eptp);
        assert forall|p: PartitionId, t: nat| #[trigger]
            l2.tlb.contains((p, t)) && live_pair(l2, gens, p, t) implies live_pair(
            l,
            gens,
            p,
            t,
        ) by {}
        assert forall|p: PartitionId| #[trigger] l2.clean(p) implies l.clean(p) by {
            assert forall|t: nat| !#[trigger] l.tlb.contains((p, t)) by {
                assert(!l2.tlb.contains((p, t)));
            }
        }
    }

    /// The CPU reads generation `gens[p]` of partition `p`, which it published: a pair that the
    /// read makes live is current already.
    pub proof fn lemma_cpu_check<C: CacheModel>(
        &self,
        l: Local,
        gens: Map<nat, nat>,
        tlb: C::State,
        p: nat,
        dead: spec_fn(PartitionId) -> Set<u64>,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
    )
        requires
            self.cpu_ok::<C>(l, gens, tlb, dead, caps, eptp),
            forall|q: nat, t: nat| #[trigger] l.tlb.contains((q, t)) ==> t <= gens[q],
        ensures
            self.cpu_ok::<C>(
                Local { phase: Phase::Checked { p, g: gens[p] }, ..l },
                gens,
                tlb,
                dead,
                caps,
                eptp,
            ),
    {
        let l2 = Local { phase: Phase::Checked { p, g: gens[p] }, ..l };
        lemma_paired_more::<C>(l, l2, tlb, eptp);
        assert forall|q: PartitionId, t: nat| #[trigger]
            l2.tlb.contains((q, t)) && live_pair(l2, gens, q, t) implies live_pair(
            l,
            gens,
            q,
            t,
        ) by {
            assert(l.tlb.contains((q, t)));
        }
        assert forall|q: PartitionId| #[trigger] l2.clean(q) implies l.clean(q) by {
            assert forall|t: nat| !#[trigger] l.tlb.contains((q, t)) by {
                assert(!l2.tlb.contains((q, t)));
            }
        }
    }

    /// The CPU enters partition `p`, having read generation `g` and flushed `p` at it or later:
    /// the pair that it takes is the one that it holds, which is live, or it holds none, and then
    /// it caches nothing under p's root.
    pub proof fn lemma_cpu_enter<C: CacheModel>(
        &self,
        l: Local,
        gens: Map<nat, nat>,
        tlb: C::State,
        p: PartitionId,
        g: nat,
        dead: spec_fn(PartitionId) -> Set<u64>,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
    )
        requires
            self.cpu_ok::<C>(l, gens, tlb, dead, caps, eptp),
            l.phase == (Phase::Checked { p, g }),
            l.flushed_gen(p) >= g,
            forall|t: nat| #[trigger] l.tlb.contains((p, t)) ==> t == l.flushed_gen(p),
            self.ept_partition(p),
        ensures
            self.cpu_ok::<C>(
                Local { phase: Phase::Inside { p }, tlb: l.tlb.insert((p, l.flushed_gen(p))), ..l },
                gens,
                tlb,
                dead,
                caps,
                eptp,
            ),
    {
        let f = l.flushed_gen(p);
        let l2 = Local { phase: Phase::Inside { p }, tlb: l.tlb.insert((p, f)), ..l };
        lemma_paired_more::<C>(l, l2, tlb, eptp);
        assert forall|q: PartitionId, t: nat| #[trigger]
            l2.tlb.contains((q, t)) && live_pair(l2, gens, q, t) implies C::ok(
            tlb,
            self.ept_history(q),
            self.ept_history(q).len() - 1,
            self.start(q, t),
            dead(q),
            caps,
            eptp(q),
        ) by {
            if q == p && t == f && !l.tlb.contains((p, f)) {
                assert forall|u: nat| !#[trigger] l.tlb.contains((p, u)) by {}
                assert(l.clean(p));
                C::lemma_ok_clean(
                    tlb,
                    self.ept_history(p),
                    self.ept_history(p).len() - 1,
                    self.start(p, f),
                    dead(p),
                    caps,
                    eptp(p),
                );
            } else {
                assert(l.tlb.contains((q, t)));
                assert(live_pair(l, gens, q, t));
            }
        }
        assert forall|q: PartitionId| #[trigger] l2.clean(q) implies l.clean(q) by {
            assert forall|t: nat| !#[trigger] l.tlb.contains((q, t)) by {
                assert(!l2.tlb.contains((q, t)));
            }
        }
    }

    /// A fill of the CPU's cache while it runs partition `q`, from q's pointer, in a context whose
    /// tags stand for q's root, keeps `cpu_ok`: the model's `lemma_fill` for q's pair; and every
    /// other partition's root differs from q's, so the fill adds nothing under it. `pm` is physical
    /// memory, which holds q's current memory, and reads the tables that hv dropped from q's EPT
    /// as not present.
    pub proof fn lemma_cpu_fill<C: CacheModel>(
        &self,
        l: Local,
        gens: Map<nat, nat>,
        tlb: C::State,
        tlb2: C::State,
        ctx: C::Ctx,
        q: PartitionId,
        pm: PhysMem,
        dead: spec_fn(PartitionId) -> Set<u64>,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        max_leaf: nat,
        max_phys: u64,
    )
        requires
            self.cpu_ok::<C>(l, gens, tlb, dead, caps, eptp),
            l.phase == (Phase::Inside { p: q }),
            l.tlb.contains((q, l.flushed_gen(q))),
            forall|t: nat| #[trigger] l.tlb.contains((q, t)) ==> t == l.flushed_gen(q),
            C::ptr(ctx) == eptp(q),
            C::fill(pm, caps, ctx, tlb, tlb2),
            C::current(tlb, ctx),
            forall|p: PartitionId, t: nat| #[trigger]
                l.tlb.contains((p, t)) && p != q ==> C::root(eptp(p)) != C::root(eptp(q)),
            forall|p: PartitionId| #[trigger]
                self.ept_partition(p) && p != q ==> C::root(eptp(p)) != C::root(eptp(q)),
            C::ptr_ok(eptp(q), caps, max_leaf, max_phys),
            0 <= self.start(q, l.flushed_gen(q)) < self.ept_history(q).len(),
            forall|k: int|
                self.start(q, l.flushed_gen(q)) <= k < self.ept_history(q).len()
                    ==> #[trigger] walks_ok::<C::F>(
                    self.ept_history(q)[k],
                    C::root(eptp(q)),
                    max_leaf,
                    max_phys,
                ),
            agrees(pm, self.ept_history(q).last()),
            C::dead_ok(pm, dead(q)),
        ensures
            self.cpu_ok::<C>(l, gens, tlb2, dead, caps, eptp),
    {
        assert forall|p: PartitionId, t: nat| #[trigger]
            l.tlb.contains((p, t)) && live_pair(l, gens, p, t) implies C::ok(
            tlb2,
            self.ept_history(p),
            self.ept_history(p).len() - 1,
            self.start(p, t),
            dead(p),
            caps,
            eptp(p),
        ) by {
            let h = self.ept_history(p);
            if p == q {
                assert(t == l.flushed_gen(q));
                C::lemma_fill(
                    pm,
                    caps,
                    ctx,
                    tlb,
                    tlb2,
                    h,
                    h.len() - 1,
                    self.start(p, t),
                    dead(p),
                    eptp(p),
                    max_leaf,
                    max_phys,
                );
            } else {
                // A fill adds only under q's root.
                C::lemma_fill_within(pm, caps, ctx, tlb, tlb2, C::root(eptp(p)));
                C::lemma_ok_within(
                    tlb,
                    tlb2,
                    h,
                    h.len() - 1,
                    self.start(p, t),
                    dead(p),
                    caps,
                    eptp(p),
                );
            }
        }
        assert forall|p: PartitionId| #[trigger]
            l.clean(p) && self.ept_partition(p) implies tlb_clean::<C>(tlb2, eptp(p)) by {
            assert(p != q) by {
                assert(l.tlb.contains((q, l.flushed_gen(q))));
            }
            C::lemma_fill_tagged(pm, caps, ctx, tlb, tlb2, |r: u64| r != C::root(eptp(p)));
        }
        // The fill's mapping is under q's root, and the CPU holds a pair of q.
        assert(paired::<C>(l, eptp, C::root(eptp(q)))) by {
            assert(l.tlb.contains((q, l.flushed_gen(q))));
        }
        C::lemma_fill_tagged(pm, caps, ctx, tlb, tlb2, |r: u64| paired::<C>(l, eptp, r));
    }

    /// hv's changes to partition `p`'s EPT, from `self` to `other`, keep `cpu_ok` for a cache that
    /// nothing else changes meanwhile, once `dead2(p)` takes the tables that they drop: the
    /// model's `lemma_steps` for each live pair of `p`. The other partitions' EPTs, and every
    /// generation's start, stay as they were. `pms(k)` is physical memory while memory `k` of p's
    /// EPT is current.
    pub proof fn lemma_cpu_call<C: CacheModel>(
        &self,
        other: &Self,
        l: Local,
        gens: Map<nat, nat>,
        tlb: C::State,
        p: PartitionId,
        s: int,
        dead: spec_fn(PartitionId) -> Set<u64>,
        dead2: spec_fn(PartitionId) -> Set<u64>,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        max_leaf: nat,
        max_phys: u64,
        pms: spec_fn(int) -> PhysMem,
    )
        requires
            self.cpu_ok::<C>(l, gens, tlb, dead, caps, eptp),
            forall|q: PartitionId|
                q != p ==> #[trigger] other.ept_history(q) == self.ept_history(q),
            forall|q: PartitionId| q != p ==> #[trigger] dead2(q) == dead(q),
            forall|q: PartitionId, t: nat| #[trigger] other.start(q, t) == self.start(q, t),
            forall|q: PartitionId| #[trigger] other.ept_partition(q) ==> self.ept_partition(q),
            self.ept_history(p).len() <= other.ept_history(p).len(),
            forall|k: int|
                0 <= k < self.ept_history(p).len() ==> #[trigger] other.ept_history(p)[k]
                    == self.ept_history(p)[k],
            C::ptr_ok(eptp(p), caps, max_leaf, max_phys),
            disciplined::<C::F>(other.ept_history(p), s, C::root(eptp(p)), 4, max_leaf, max_phys),
            forall|t: nat| #[trigger]
                l.tlb.contains((p, t)) && live_pair(l, gens, p, t) ==> 0 <= s <= self.start(p, t)
                    && self.start(p, t) < self.ept_history(p).len(),
            forall|k: int|
                self.ept_history(p).len() - 1 < k < other.ept_history(p).len() ==> agrees(
                    #[trigger] pms(k),
                    other.ept_history(p)[k],
                ),
            dead(p) <= dead2(p),
            forall|k: int, t: u64|
                self.ept_history(p).len() - 1 <= k < other.ept_history(p).len() - 1
                    && #[trigger] dropped::<C::F>(other.ept_history(p), k, C::root(eptp(p)), 4, t)
                    ==> dead2(p).contains(t),
        ensures
            other.cpu_ok::<C>(l, gens, tlb, dead2, caps, eptp),
    {
        let h = self.ept_history(p);
        let h2 = other.ept_history(p);
        assert forall|q: PartitionId, t: nat| #[trigger]
            l.tlb.contains((q, t)) && live_pair(l, gens, q, t) implies C::ok(
            tlb,
            other.ept_history(q),
            other.ept_history(q).len() - 1,
            other.start(q, t),
            dead2(q),
            caps,
            eptp(q),
        ) by {
            if q == p {
                let fi = self.start(p, t);
                assert(C::ok(tlb, h, h.len() - 1, fi, dead(p), caps, eptp(p)));
                C::lemma_ok_prefix(tlb, h, h2, h.len() - 1, fi, dead(p), caps, eptp(p));
                C::lemma_steps(
                    tlb,
                    h2,
                    s,
                    h.len() - 1,
                    h2.len() - 1,
                    fi,
                    dead(p),
                    dead2(p),
                    caps,
                    eptp(p),
                    max_leaf,
                    max_phys,
                    pms,
                );
            }
        }
    }

    /// The release of table `table` from what partition `p`'s unmaps dropped keeps `cpu_ok` once
    /// no memory of p's EPT reaches it from the start of any live pair of `p` on: the model's
    /// `lemma_release`. An unmap's wait makes every live pair of `p` current, and the memory that
    /// was current when the unmap's generation began comes after the unmap gave the table up.
    pub proof fn lemma_cpu_release<C: CacheModel>(
        &self,
        l: Local,
        gens: Map<nat, nat>,
        tlb: C::State,
        p: PartitionId,
        table: u64,
        dead: spec_fn(PartitionId) -> Set<u64>,
        dead2: spec_fn(PartitionId) -> Set<u64>,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
        max_leaf: nat,
        max_phys: u64,
    )
        requires
            self.cpu_ok::<C>(l, gens, tlb, dead, caps, eptp),
            forall|q: PartitionId| q != p ==> #[trigger] dead2(q) == dead(q),
            dead2(p) == dead(p).remove(table),
            C::ptr_ok(eptp(p), caps, max_leaf, max_phys),
            forall|t: nat| #[trigger]
                l.tlb.contains((p, t)) && live_pair(l, gens, p, t) ==> {
                    &&& 0 <= self.start(p, t) < self.ept_history(p).len()
                    &&& forall|k: int|
                        #![trigger self.ept_history(p)[k]]
                        self.start(p, t) <= k < self.ept_history(p).len() ==> {
                            &&& walks_ok::<C::F>(
                                self.ept_history(p)[k],
                                C::root(eptp(p)),
                                max_leaf,
                                max_phys,
                            )
                            &&& unvisited::<C::F>(
                                self.ept_history(p)[k],
                                C::root(eptp(p)),
                                4,
                                table,
                            )
                        }
                },
        ensures
            self.cpu_ok::<C>(l, gens, tlb, dead2, caps, eptp),
    {
        assert forall|q: PartitionId, t: nat| #[trigger]
            l.tlb.contains((q, t)) && live_pair(l, gens, q, t) implies C::ok(
            tlb,
            self.ept_history(q),
            self.ept_history(q).len() - 1,
            self.start(q, t),
            dead2(q),
            caps,
            eptp(q),
        ) by {
            if q == p {
                let h = self.ept_history(p);
                C::lemma_release(
                    tlb,
                    h,
                    h.len() - 1,
                    self.start(p, t),
                    dead(p),
                    table,
                    caps,
                    eptp(p),
                    max_leaf,
                    max_phys,
                );
            }
        }
    }

    /// A step of the table that changes no EPT, such as a new generation, or a new partition,
    /// which no CPU caches anything of, keeps `cpu_ok`, as long as the CPU's live pairs keep their
    /// starts, and were live before.
    pub proof fn lemma_cpu_kept<C: CacheModel>(
        &self,
        other: &Self,
        l: Local,
        gens: Map<nat, nat>,
        gens2: Map<nat, nat>,
        tlb: C::State,
        dead: spec_fn(PartitionId) -> Set<u64>,
        caps: C::Caps,
        eptp: spec_fn(PartitionId) -> u64,
    )
        requires
            self.cpu_ok::<C>(l, gens, tlb, dead, caps, eptp),
            forall|p: PartitionId, t: nat| #[trigger]
                l.tlb.contains((p, t)) && live_pair(l, gens2, p, t) ==> {
                    &&& live_pair(l, gens, p, t)
                    &&& other.ept_history(p) == self.ept_history(p)
                    &&& other.start(p, t) == self.start(p, t)
                },
            forall|p: PartitionId| #[trigger]
                l.clean(p) && other.ept_partition(p) && !self.ept_partition(p) ==> tlb_clean::<C>(
                    tlb,
                    eptp(p),
                ),
        ensures
            other.cpu_ok::<C>(l, gens2, tlb, dead, caps, eptp),
    {
    }
}

} // verus!
