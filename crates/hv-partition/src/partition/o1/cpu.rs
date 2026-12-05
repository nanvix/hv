// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The per-CPU side of O1 and O2: what a CPU really caches stays what hv-paging's model allows
//! for each of its live pairs (`cpu_ok`), through each step that changes it.
//! - The CPU's own steps: its processor's fills and evictions (`lemma_cpu_fill`,
//!   `lemma_cpu_evict`), and its protocol steps, which publish a partition, read its generation,
//!   flush it with INVEPT, enter it, and purge (`lemma_cpu_publish`, `lemma_cpu_check`,
//!   `lemma_cpu_flush`, `lemma_cpu_enter`, `lemma_cpu_empty`).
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
//! A CPU caches only mappings tagged with the EPT roots of partitions that it holds pairs of
//! (`tags_paired`). A new partition's root comes from the pool, and no CPU holds a pair of the
//! new partition, so the partition starts with nothing cached under its root
//! (`lemma_unpaired`).

use hv_hwspec::addr::{PhysMem, frame_number};
use hv_hwspec::ept::{EptCaps, EptTranslation, ept_is_leaf, ept_phys_addr, eptrta};
use hv_hwspec::tlb::{
    CombinedCached, GuestPhysCached, InveptType, TlbContext, TlbState, invept, tlb_evicts, tlb_fill,
};
use hv_paging::ept::Ept;
use hv_paging::ept::cache::{
    dead_ok, dropped, eptp_ok, lemma_evict, lemma_fill, lemma_release, lemma_steps, read_from,
    target, tlb_ok, translated, walks_ok,
};
use hv_paging::table::spec::{agrees, disciplined, unvisited};
use hv_shootdown::protocol::{Local, Phase};
use hv_spec::prim::*;
use vstd::prelude::*;

use super::*;

verus! {

/// Whether hardware cache `tlb` holds nothing tagged with the EPTRTA of `eptp`.
pub open spec fn tlb_clean(tlb: TlbState, eptp: u64) -> bool {
    &&& forall|g: GuestPhysCached| #[trigger]
        tlb.guest_phys.contains(g) ==> g.eptrta != eptrta(eptp)
    &&& forall|m: CombinedCached| #[trigger] tlb.combined.contains(m) ==> m.eptrta != eptrta(eptp)
}

/// Whether `tlb2` holds, of what's tagged with the EPTRTA of `eptp`, only what `tlb` holds.
pub open spec fn tagged_within(tlb2: TlbState, tlb: TlbState, eptp: u64) -> bool {
    &&& forall|g: GuestPhysCached| #[trigger]
        tlb2.guest_phys.contains(g) && g.eptrta == eptrta(eptp) ==> tlb.guest_phys.contains(g)
    &&& forall|m: CombinedCached| #[trigger]
        tlb2.combined.contains(m) && m.eptrta == eptrta(eptp) ==> tlb.combined.contains(m)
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

/// Whether a CPU whose protocol state is `l` holds a pair of a partition whose EPT root, as the
/// EPT pointers `eptp` locate it, is `rta`.
pub open spec fn paired(l: Local, eptp: spec_fn(PartitionId) -> u64, rta: u64) -> bool {
    exists|p: PartitionId, t: nat| #[trigger] l.tlb.contains((p, t)) && eptrta(eptp(p)) == rta
}

/// Whether every mapping in hardware cache `tlb` is tagged with the EPTRTA of a partition that
/// the CPU, whose protocol state is `l`, holds a pair of. The CPU fills only while it runs a
/// partition, which it holds a pair of. It drops a partition's pairs only by flushing the
/// partition or by a purge, and either one drops what the cache holds of the partition. So the
/// cache holds nothing tagged with a frame that's the root of no such partition, such as a new
/// partition's root, which comes from the pool (`lemma_unpaired`).
pub open spec fn tags_paired(l: Local, tlb: TlbState, eptp: spec_fn(PartitionId) -> u64) -> bool {
    &&& forall|g: GuestPhysCached| #[trigger]
        tlb.guest_phys.contains(g) ==> paired(l, eptp, g.eptrta)
    &&& forall|m: CombinedCached| #[trigger] tlb.combined.contains(m) ==> paired(l, eptp, m.eptrta)
}

/// A CPU whose cache's tags are paired caches nothing tagged with the EPT root of partition `p`
/// when no partition that it holds a pair of has that root.
pub proof fn lemma_unpaired(
    l: Local,
    tlb: TlbState,
    eptp: spec_fn(PartitionId) -> u64,
    p: PartitionId,
)
    requires
        tags_paired(l, tlb, eptp),
        forall|q: PartitionId, t: nat| #[trigger]
            l.tlb.contains((q, t)) ==> eptrta(eptp(q)) != eptrta(eptp(p)),
    ensures
        tlb_clean(tlb, eptp(p)),
{
    assert forall|g: GuestPhysCached| #[trigger] tlb.guest_phys.contains(g) implies g.eptrta
        != eptrta(eptp(p)) by {
        assert(paired(l, eptp, g.eptrta));
        let (q, t) = choose|q: PartitionId, t: nat| #[trigger]
            l.tlb.contains((q, t)) && eptrta(eptp(q)) == g.eptrta;
        assert(l.tlb.contains((q, t)));
    }
    assert forall|m: CombinedCached| #[trigger] tlb.combined.contains(m) implies m.eptrta != eptrta(
        eptp(p),
    ) by {
        assert(paired(l, eptp, m.eptrta));
        let (q, t) = choose|q: PartitionId, t: nat| #[trigger]
            l.tlb.contains((q, t)) && eptrta(eptp(q)) == m.eptrta;
        assert(l.tlb.contains((q, t)));
    }
}

/// A CPU that holds at least the pairs of `l` keeps the cache's tags paired.
pub(super) proof fn lemma_paired_more(
    l: Local,
    l2: Local,
    tlb: TlbState,
    eptp: spec_fn(PartitionId) -> u64,
)
    requires
        tags_paired(l, tlb, eptp),
        l.tlb <= l2.tlb,
    ensures
        tags_paired(l2, tlb, eptp),
{
    assert forall|rta: u64| paired(l, eptp, rta) implies #[trigger] paired(l2, eptp, rta) by {
        let (q, t) = choose|q: PartitionId, t: nat| #[trigger]
            l.tlb.contains((q, t)) && eptrta(eptp(q)) == rta;
        assert(l2.tlb.contains((q, t)));
    }
}

/// `tlb_ok` depends only on what's tagged with the EPTRTA of `eptp`.
proof fn lemma_tagged(
    tlb: TlbState,
    tlb2: TlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    caps: EptCaps,
    eptp: u64,
)
    requires
        tlb_ok(tlb, h, n, fi, dead, caps, eptp),
        tagged_within(tlb2, tlb, eptp),
    ensures
        tlb_ok(tlb2, h, n, fi, dead, caps, eptp),
{
}

/// A cache that holds nothing tagged with the EPTRTA of `eptp` is what hv-paging's model allows,
/// from any memory on.
pub(super) proof fn lemma_clean_ok(
    tlb: TlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    caps: EptCaps,
    eptp: u64,
)
    requires
        tlb_clean(tlb, eptp),
    ensures
        tlb_ok(tlb, h, n, fi, dead, caps, eptp),
{
}

/// `tlb_ok` reads only the memories up to `n`, so a history that extends `h` from there keeps it.
pub(super) proof fn lemma_prefix(
    tlb: TlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    h2: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    caps: EptCaps,
    eptp: u64,
)
    requires
        tlb_ok(tlb, h, n, fi, dead, caps, eptp),
        0 <= fi,
        forall|k: int| 0 <= k <= n ==> #[trigger] h2[k] == h[k],
    ensures
        tlb_ok(tlb, h2, n, fi, dead, caps, eptp),
{
    assert forall|c: GuestPhysCached| #[trigger]
        tlb.guest_phys.contains(c) && c.eptrta == eptrta(eptp) implies {
        &&& exists|k: int| fi <= k <= n && #[trigger] read_from(h2[k], caps, eptp, c)
        &&& !ept_is_leaf(c.entry, c.level) ==> read_from(h2[n], caps, eptp, c) || dead.contains(
            target(c),
        )
    } by {
        let k = choose|k: int| fi <= k <= n && #[trigger] read_from(h[k], caps, eptp, c);
        assert(h2[k] == h[k]);
        assert(h2[n] == h[n]);
    }
    assert forall|m: CombinedCached| #[trigger]
        tlb.combined.contains(m) && m.eptrta == eptrta(eptp) implies exists|
        k: int,
        gpa: u64,
        t: EptTranslation,
    |
        fi <= k <= n && #[trigger] translated(h2[k], eptp, gpa, t) && frame_number(m.frame)
            == frame_number(ept_phys_addr(t, gpa)) && m.perms.within(t.perms) by {
        let (k, gpa, t) = choose|k: int, gpa: u64, t: EptTranslation|
            fi <= k <= n && #[trigger] translated(h[k], eptp, gpa, t) && frame_number(m.frame)
                == frame_number(ept_phys_addr(t, gpa)) && m.perms.within(t.perms);
        assert(h2[k] == h[k]);
        assert(translated(h2[k], eptp, gpa, t));
    }
}

impl<A: AddressSpace<F = Ept>, S: Shootdown, E: RootEpt<F = Ept>, I: Iommu, V: Vps> Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    /// A cache that holds nothing is what the model allows, whatever the CPU's pairs: at boot, and
    /// after a purge, which invalidates every EPTRTA's mappings.
    pub proof fn lemma_cpu_empty(
        &self,
        l: Local,
        gens: Map<nat, nat>,
        tlb: TlbState,
        dead: spec_fn(PartitionId) -> Set<u64>,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
    )
        requires
            tlb.guest_phys.is_empty(),
            tlb.combined.is_empty(),
        ensures
            self.cpu_ok(l, gens, tlb, dead, caps, eptp),
    {
    }

    /// Evictions, INVEPT and INVVPID only remove mappings, so they keep `cpu_ok`.
    pub proof fn lemma_cpu_evict(
        &self,
        l: Local,
        gens: Map<nat, nat>,
        tlb: TlbState,
        tlb2: TlbState,
        dead: spec_fn(PartitionId) -> Set<u64>,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
    )
        requires
            self.cpu_ok(l, gens, tlb, dead, caps, eptp),
            tlb_evicts(tlb, tlb2),
        ensures
            self.cpu_ok(l, gens, tlb2, dead, caps, eptp),
    {
        assert forall|p: PartitionId, t: nat| #[trigger]
            l.tlb.contains((p, t)) && live_pair(l, gens, p, t) implies tlb_ok(
            tlb2,
            self.ept_history(p),
            self.ept_history(p).len() - 1,
            self.start(p, t),
            dead(p),
            caps,
            eptp(p),
        ) by {
            lemma_evict(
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
        assert forall|c: GuestPhysCached| #[trigger] tlb2.guest_phys.contains(c) implies paired(
            l,
            eptp,
            c.eptrta,
        ) by {
            assert(tlb.guest_phys.contains(c));
        }
        assert forall|m: CombinedCached| #[trigger] tlb2.combined.contains(m) implies paired(
            l,
            eptp,
            m.eptrta,
        ) by {
            assert(tlb.combined.contains(m));
        }
    }

    /// The CPU's flush of partition `p` at generation `g`, with INVEPT for p's EPT pointer, drops
    /// its pairs for `p` and leaves nothing tagged with p's EPTRTA.
    pub proof fn lemma_cpu_flush(
        &self,
        l: Local,
        gens: Map<nat, nat>,
        tlb: TlbState,
        tlb2: TlbState,
        kind: InveptType,
        p: PartitionId,
        g: nat,
        dead: spec_fn(PartitionId) -> Set<u64>,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
    )
        requires
            self.cpu_ok(l, gens, tlb, dead, caps, eptp),
            invept(tlb, tlb2, kind, eptp(p)),
        ensures
            self.cpu_ok(l.flush(p, g), gens, tlb2, dead, caps, eptp),
    {
        self.lemma_cpu_evict(l, gens, tlb, tlb2, dead, caps, eptp);
        let l2 = l.flush(p, g);
        assert forall|q: PartitionId, t: nat| #[trigger]
            l2.tlb.contains((q, t)) && live_pair(l2, gens, q, t) implies tlb_ok(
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
        assert forall|q: PartitionId| #[trigger]
            l2.clean(q) && self.ept_partition(q) implies tlb_clean(tlb2, eptp(q)) by {
            if q != p {
                assert forall|t: nat| !#[trigger] l.tlb.contains((q, t)) by {
                    assert(!l2.tlb.contains((q, t)));
                }
                assert(l.clean(q));
            }
        }
        // INVEPT for p's EPT pointer leaves nothing tagged with p's EPTRTA, so what's left is
        // tagged with another partition's, whose pairs the flush keeps.
        assert forall|c: GuestPhysCached| #[trigger] tlb2.guest_phys.contains(c) implies paired(
            l2,
            eptp,
            c.eptrta,
        ) by {
            assert(paired(l, eptp, c.eptrta));
            let (q, t) = choose|q: PartitionId, t: nat| #[trigger]
                l.tlb.contains((q, t)) && eptrta(eptp(q)) == c.eptrta;
            assert(l2.tlb.contains((q, t)));
        }
        assert forall|m: CombinedCached| #[trigger] tlb2.combined.contains(m) implies paired(
            l2,
            eptp,
            m.eptrta,
        ) by {
            assert(paired(l, eptp, m.eptrta));
            let (q, t) = choose|q: PartitionId, t: nat| #[trigger]
                l.tlb.contains((q, t)) && eptrta(eptp(q)) == m.eptrta;
            assert(l2.tlb.contains((q, t)));
        }
    }

    /// The CPU publishes that it dispatches partition `q`: its live pairs are now only its current
    /// ones.
    pub proof fn lemma_cpu_publish(
        &self,
        l: Local,
        gens: Map<nat, nat>,
        tlb: TlbState,
        q: nat,
        dead: spec_fn(PartitionId) -> Set<u64>,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
    )
        requires
            self.cpu_ok(l, gens, tlb, dead, caps, eptp),
        ensures
            self.cpu_ok(
                Local { phase: Phase::Published { p: q }, ..l },
                gens,
                tlb,
                dead,
                caps,
                eptp,
            ),
    {
        let l2 = Local { phase: Phase::Published { p: q }, ..l };
        lemma_paired_more(l, l2, tlb, eptp);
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
    pub proof fn lemma_cpu_check(
        &self,
        l: Local,
        gens: Map<nat, nat>,
        tlb: TlbState,
        p: nat,
        dead: spec_fn(PartitionId) -> Set<u64>,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
    )
        requires
            self.cpu_ok(l, gens, tlb, dead, caps, eptp),
            forall|q: nat, t: nat| #[trigger] l.tlb.contains((q, t)) ==> t <= gens[q],
        ensures
            self.cpu_ok(
                Local { phase: Phase::Checked { p, g: gens[p] }, ..l },
                gens,
                tlb,
                dead,
                caps,
                eptp,
            ),
    {
        let l2 = Local { phase: Phase::Checked { p, g: gens[p] }, ..l };
        lemma_paired_more(l, l2, tlb, eptp);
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
    /// it caches nothing tagged with p's EPTRTA.
    pub proof fn lemma_cpu_enter(
        &self,
        l: Local,
        gens: Map<nat, nat>,
        tlb: TlbState,
        p: PartitionId,
        g: nat,
        dead: spec_fn(PartitionId) -> Set<u64>,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
    )
        requires
            self.cpu_ok(l, gens, tlb, dead, caps, eptp),
            l.phase == (Phase::Checked { p, g }),
            l.flushed_gen(p) >= g,
            forall|t: nat| #[trigger] l.tlb.contains((p, t)) ==> t == l.flushed_gen(p),
            self.ept_partition(p),
        ensures
            self.cpu_ok(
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
        lemma_paired_more(l, l2, tlb, eptp);
        assert forall|q: PartitionId, t: nat| #[trigger]
            l2.tlb.contains((q, t)) && live_pair(l2, gens, q, t) implies tlb_ok(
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
                lemma_clean_ok(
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

    /// A fill of the CPU's cache while it runs partition `q`, with q's EPT pointer, keeps
    /// `cpu_ok`: hv-paging's `lemma_fill` for q's pair; and every other partition's EPTRTA differs
    /// from q's, so the fill adds nothing tagged with it. `pm` is physical memory, which holds q's
    /// current memory, and reads the tables that hv dropped from q's EPT as not present.
    pub proof fn lemma_cpu_fill(
        &self,
        l: Local,
        gens: Map<nat, nat>,
        tlb: TlbState,
        tlb2: TlbState,
        ctx: TlbContext,
        q: PartitionId,
        pm: PhysMem,
        dead: spec_fn(PartitionId) -> Set<u64>,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
        max_leaf: nat,
        max_phys: u64,
    )
        requires
            self.cpu_ok(l, gens, tlb, dead, caps, eptp),
            l.phase == (Phase::Inside { p: q }),
            l.tlb.contains((q, l.flushed_gen(q))),
            forall|t: nat| #[trigger] l.tlb.contains((q, t)) ==> t == l.flushed_gen(q),
            ctx.eptp == eptp(q),
            tlb_fill(pm, caps, ctx, tlb, tlb2),
            forall|p: PartitionId, t: nat| #[trigger]
                l.tlb.contains((p, t)) && p != q ==> eptrta(eptp(p)) != eptrta(eptp(q)),
            forall|p: PartitionId| #[trigger]
                self.ept_partition(p) && p != q ==> eptrta(eptp(p)) != eptrta(eptp(q)),
            eptp_ok(eptp(q), caps, max_leaf, max_phys),
            0 <= self.start(q, l.flushed_gen(q)) < self.ept_history(q).len(),
            forall|k: int|
                self.start(q, l.flushed_gen(q)) <= k < self.ept_history(q).len()
                    ==> #[trigger] walks_ok(self.ept_history(q)[k], eptp(q), max_leaf, max_phys),
            agrees(pm, self.ept_history(q).last()),
            dead_ok(pm, dead(q)),
        ensures
            self.cpu_ok(l, gens, tlb2, dead, caps, eptp),
    {
        // A fill adds one mapping, tagged with q's EPTRTA.
        assert forall|p: PartitionId|
            p != q && eptrta(eptp(p)) != eptrta(eptp(q)) implies #[trigger] tagged_within(
            tlb2,
            tlb,
            eptp(p),
        ) by {}
        assert forall|p: PartitionId, t: nat| #[trigger]
            l.tlb.contains((p, t)) && live_pair(l, gens, p, t) implies tlb_ok(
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
                lemma_fill(
                    tlb,
                    tlb2,
                    ctx,
                    h,
                    h.len() - 1,
                    self.start(p, t),
                    dead(p),
                    caps,
                    eptp(p),
                    max_leaf,
                    max_phys,
                    pm,
                );
            } else {
                assert(tagged_within(tlb2, tlb, eptp(p)));
                lemma_tagged(tlb, tlb2, h, h.len() - 1, self.start(p, t), dead(p), caps, eptp(p));
            }
        }
        assert forall|p: PartitionId| #[trigger]
            l.clean(p) && self.ept_partition(p) implies tlb_clean(tlb2, eptp(p)) by {
            assert(p != q) by {
                assert(l.tlb.contains((q, l.flushed_gen(q))));
            }
            assert(tagged_within(tlb2, tlb, eptp(p)));
        }
        // The fill's mapping is tagged with q's EPTRTA, and the CPU holds a pair of q.
        assert(paired(l, eptp, eptrta(eptp(q)))) by {
            assert(l.tlb.contains((q, l.flushed_gen(q))));
        }
        assert forall|c: GuestPhysCached| #[trigger] tlb2.guest_phys.contains(c) implies paired(
            l,
            eptp,
            c.eptrta,
        ) by {
            if !tlb.guest_phys.contains(c) {
                assert(c.eptrta == eptrta(ctx.eptp));
            }
        }
        assert forall|m: CombinedCached| #[trigger] tlb2.combined.contains(m) implies paired(
            l,
            eptp,
            m.eptrta,
        ) by {
            if !tlb.combined.contains(m) {
                assert(m.eptrta == eptrta(ctx.eptp));
            }
        }
    }

    /// hv's changes to partition `p`'s EPT, from `self` to `other`, keep `cpu_ok` for a cache that
    /// nothing else changes meanwhile, once `dead2(p)` takes the tables that they drop:
    /// hv-paging's `lemma_steps` for each live pair of `p`. The other partitions' EPTs, and every
    /// generation's start, stay as they were. `pms(k)` is physical memory while memory `k` of p's
    /// EPT is current.
    pub proof fn lemma_cpu_call(
        &self,
        other: &Self,
        l: Local,
        gens: Map<nat, nat>,
        tlb: TlbState,
        p: PartitionId,
        s: int,
        dead: spec_fn(PartitionId) -> Set<u64>,
        dead2: spec_fn(PartitionId) -> Set<u64>,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
        max_leaf: nat,
        max_phys: u64,
        pms: spec_fn(int) -> PhysMem,
    )
        requires
            self.cpu_ok(l, gens, tlb, dead, caps, eptp),
            forall|q: PartitionId|
                q != p ==> #[trigger] other.ept_history(q) == self.ept_history(q),
            forall|q: PartitionId| q != p ==> #[trigger] dead2(q) == dead(q),
            forall|q: PartitionId, t: nat| #[trigger] other.start(q, t) == self.start(q, t),
            forall|q: PartitionId| #[trigger] other.ept_partition(q) ==> self.ept_partition(q),
            self.ept_history(p).len() <= other.ept_history(p).len(),
            forall|k: int|
                0 <= k < self.ept_history(p).len() ==> #[trigger] other.ept_history(p)[k]
                    == self.ept_history(p)[k],
            eptp_ok(eptp(p), caps, max_leaf, max_phys),
            disciplined::<Ept>(other.ept_history(p), s, eptrta(eptp(p)), 4, max_leaf, max_phys),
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
                    && #[trigger] dropped(other.ept_history(p), k, eptrta(eptp(p)), t) ==> dead2(
                    p,
                ).contains(t),
        ensures
            other.cpu_ok(l, gens, tlb, dead2, caps, eptp),
    {
        let h = self.ept_history(p);
        let h2 = other.ept_history(p);
        assert forall|q: PartitionId, t: nat| #[trigger]
            l.tlb.contains((q, t)) && live_pair(l, gens, q, t) implies tlb_ok(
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
                assert(tlb_ok(tlb, h, h.len() - 1, fi, dead(p), caps, eptp(p)));
                lemma_prefix(tlb, h, h2, h.len() - 1, fi, dead(p), caps, eptp(p));
                lemma_steps(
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
    /// no memory of p's EPT reaches it from the start of any live pair of `p` on: hv-paging's
    /// `lemma_release`. An unmap's wait makes every live pair of `p` current, and the memory that
    /// was current when the unmap's generation began comes after the unmap gave the table up.
    pub proof fn lemma_cpu_release(
        &self,
        l: Local,
        gens: Map<nat, nat>,
        tlb: TlbState,
        p: PartitionId,
        table: u64,
        dead: spec_fn(PartitionId) -> Set<u64>,
        dead2: spec_fn(PartitionId) -> Set<u64>,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
        max_leaf: nat,
        max_phys: u64,
    )
        requires
            self.cpu_ok(l, gens, tlb, dead, caps, eptp),
            forall|q: PartitionId| q != p ==> #[trigger] dead2(q) == dead(q),
            dead2(p) == dead(p).remove(table),
            eptp_ok(eptp(p), caps, max_leaf, max_phys),
            forall|t: nat| #[trigger]
                l.tlb.contains((p, t)) && live_pair(l, gens, p, t) ==> {
                    &&& 0 <= self.start(p, t) < self.ept_history(p).len()
                    &&& forall|k: int|
                        #![trigger self.ept_history(p)[k]]
                        self.start(p, t) <= k < self.ept_history(p).len() ==> {
                            &&& walks_ok(self.ept_history(p)[k], eptp(p), max_leaf, max_phys)
                            &&& unvisited::<Ept>(self.ept_history(p)[k], eptrta(eptp(p)), 4, table)
                        }
                },
        ensures
            self.cpu_ok(l, gens, tlb, dead2, caps, eptp),
    {
        assert forall|q: PartitionId, t: nat| #[trigger]
            l.tlb.contains((q, t)) && live_pair(l, gens, q, t) implies tlb_ok(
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
                lemma_release(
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
    pub proof fn lemma_cpu_kept(
        &self,
        other: &Self,
        l: Local,
        gens: Map<nat, nat>,
        gens2: Map<nat, nat>,
        tlb: TlbState,
        dead: spec_fn(PartitionId) -> Set<u64>,
        caps: EptCaps,
        eptp: spec_fn(PartitionId) -> u64,
    )
        requires
            self.cpu_ok(l, gens, tlb, dead, caps, eptp),
            forall|p: PartitionId, t: nat| #[trigger]
                l.tlb.contains((p, t)) && live_pair(l, gens2, p, t) ==> {
                    &&& live_pair(l, gens, p, t)
                    &&& other.ept_history(p) == self.ept_history(p)
                    &&& other.start(p, t) == self.start(p, t)
                },
            forall|p: PartitionId| #[trigger]
                l.clean(p) && other.ept_partition(p) && !self.ept_partition(p) ==> tlb_clean(
                    tlb,
                    eptp(p),
                ),
        ensures
            other.cpu_ok(l, gens2, tlb, dead, caps, eptp),
    {
    }
}

} // verus!
