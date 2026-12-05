// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! One CPU's cache through one hold of the partition table's lock (T4's O1, option (B') of
//! 2026-12-04).
//!
//! While a call holds the table's lock and changes EPTs, the other CPUs go on. Each one fills its
//! cache and evicts from it, and takes the shootdown protocol's steps on its own state: it
//! publishes, checks, flushes and enters partitions, and purges. A trace of one CPU through a hold
//! (`CpuTrace`) lists those steps (`cpu_step`). Besides H1 for each fill, it takes two facts of the
//! hold's timeline (`Timeline`, and composition.md):
//! - each EPT's memories only follow one another;
//! - a check of a partition reads a generation that's at least the one at the hold's start, and
//!   that began at or before the memory current then.
//!
//! From them, every mapping that the CPU caches stays tagged with a partition that it holds a pair
//! of (`lemma_hold_tags`), and, for each live pair of a partition that the hold keeps, what the CPU
//! caches at the end is what hv-paging's model allows (`pair::lemma_hold_pair`).
//!
//! Each IOMMU goes through a hold by a trace of its own, which keeps its caches within the root's
//! device domain's bound (`units`).

use hv_hwspec::addr::PhysMem;
use hv_hwspec::ept::{EptCaps, eptrta};
use hv_hwspec::tlb::{
    CombinedCached, GuestPhysCached, InveptType, TlbContext, TlbState, invept, tlb_evicts, tlb_fill,
};
use hv_paging::ept::model::EptCache;
use hv_shootdown::protocol::{Local, Phase};
use hv_spec::prim::*;
use vstd::prelude::*;

use super::cpu::{lemma_paired_more, paired, tags_paired};

pub mod build;
pub mod call;
pub mod pair;
pub mod system;
pub mod units;

verus! {

/// A step of one CPU during a hold of the partition table's lock.
pub enum CpuStep {
    /// The processor fills its cache while the CPU runs a partition.
    Fill,
    /// The processor evicts mappings from its cache.
    Evict,
    /// The CPU publishes partition `q`.
    Publish { q: nat },
    /// The CPU reads generation `g` of partition `q`, which it published.
    Check { q: nat, g: nat },
    /// The CPU flushes partition `q` at generation `g`, which it read, with INVEPT of type `kind`
    /// for q's EPT pointer.
    Flush { q: nat, g: nat, kind: InveptType },
    /// The CPU enters partition `q`, having read generation `g` and flushed `q` at it or later.
    Enter { q: nat, g: nat },
    /// The CPU reads purge round `r`.
    BeginPurge { r: nat },
    /// The CPU purges its pairs, once an all-context INVEPT has left its cache empty.
    Purge,
}

/// Whether step `step` takes a CPU's protocol state from `l` to `l2` and its cache from `tlb` to
/// `tlb2`, with physical memory `pm` and the processor's context `ctx`, and `eptp` the partitions'
/// EPT pointers. The protocol steps are hv-shootdown's transitions of the CPU's own state, with
/// the INVEPT of a flush.
pub open spec fn cpu_step(
    step: CpuStep,
    l: Local,
    l2: Local,
    tlb: TlbState,
    tlb2: TlbState,
    pm: PhysMem,
    caps: EptCaps,
    ctx: TlbContext,
    eptp: spec_fn(PartitionId) -> u64,
) -> bool {
    match step {
        CpuStep::Fill => l2 == l && match l.phase {
            Phase::Inside { p: q } => ctx.eptp == eptp(q) && tlb_fill(pm, caps, ctx, tlb, tlb2),
            _ => false,
        },
        CpuStep::Evict => l2 == l && tlb_evicts(tlb, tlb2),
        CpuStep::Publish { q } => tlb2 == tlb && l2 == (Local {
            phase: Phase::Published { p: q },
            ..l
        }),
        CpuStep::Check { q, g } => {
            &&& tlb2 == tlb
            &&& l.phase.partition() == Some(q)
            &&& l2 == (Local { phase: Phase::Checked { p: q, g }, ..l })
        },
        CpuStep::Flush { q, g, kind } => {
            &&& l.phase == (Phase::Checked { p: q, g })
            &&& l2 == l.flush(q, g)
            &&& invept(tlb, tlb2, kind, eptp(q))
        },
        CpuStep::Enter { q, g } => {
            &&& tlb2 == tlb
            &&& l.phase == (Phase::Checked { p: q, g })
            &&& l.flushed_gen(q) >= g
            &&& l2 == (Local {
                phase: Phase::Inside { p: q },
                tlb: l.tlb.insert((q, l.flushed_gen(q))),
                ..l
            })
        },
        CpuStep::BeginPurge { r } => tlb2 == tlb && l2 == (Local { purging: Some(r), ..l }),
        CpuStep::Purge => {
            &&& tlb2 == tlb
            &&& l.purging is Some
            &&& tlb.guest_phys.is_empty()
            &&& tlb.combined.is_empty()
            &&& l2 == (Local { tlb: l.purged(), purging: None, ..l })
        },
    }
}

/// Whether step `step` flushes partition `p`.
pub open spec fn flushes(step: CpuStep, p: nat) -> bool {
    match step {
        CpuStep::Flush { q, .. } => q == p,
        _ => false,
    }
}

/// Whether CPU state `l` holds the pair of the partition that it runs, if it runs one, as
/// hv-shootdown's `Local::ok` says.
pub open spec fn runs_paired(l: Local) -> bool {
    match l.phase {
        Phase::Inside { p } => l.tlb.contains((p, l.flushed_gen(p))),
        _ => true,
    }
}

/// Whether CPU state `l` runs partition `p`, or has read a generation of `p` that `g` isn't behind:
/// the ways other than being current that a pair `(p, g)` is live (`live_pair`).
pub open spec fn running(l: Local, p: nat, g: nat) -> bool {
    match l.phase {
        Phase::Inside { p: q } => q == p,
        Phase::Checked { p: q, g: read } => q == p && read <= g,
        _ => false,
    }
}

/// One CPU through a hold of the partition table's lock: its protocol states `ls(0)` to `ls(len)`
/// and caches `tlbs(0)` to `tlbs(len)`, step `j` being `steps(j)`, with physical memory `pm(j)` and
/// the processor's context `ctx(j)`.
pub struct CpuTrace {
    pub ls: spec_fn(int) -> Local,
    pub tlbs: spec_fn(int) -> TlbState,
    pub steps: spec_fn(int) -> CpuStep,
    pub len: int,
    pub pm: spec_fn(int) -> PhysMem,
    pub ctx: spec_fn(int) -> TlbContext,
}

impl CpuTrace {
    /// Step `j` is one of the CPU's (`cpu_step`), with `eptp` the partitions' EPT pointers.
    pub open spec fn step(self, caps: EptCaps, eptp: spec_fn(PartitionId) -> u64, j: int) -> bool {
        cpu_step(
            (self.steps)(j),
            (self.ls)(j),
            (self.ls)(j + 1),
            (self.tlbs)(j),
            (self.tlbs)(j + 1),
            (self.pm)(j),
            caps,
            (self.ctx)(j),
            eptp,
        )
    }

    /// Each of the trace's steps is one of the CPU's.
    pub open spec fn ok(self, caps: EptCaps, eptp: spec_fn(PartitionId) -> u64) -> bool {
        &&& 0 <= self.len
        &&& forall|j: int| 0 <= j < self.len ==> #[trigger] self.step(caps, eptp, j)
    }
}

/// A hold's timeline, which a CPU's trace through it takes besides H1 (composition.md's T4
/// hypotheses). `kept` holds the partitions that the hold keeps. For each one, `p`, the memory of
/// p's EPT current at step `j` is `at(p, j)`, from `n(p)`, current at the hold's start, to
/// `n2(p)`, current at its end. Its generation at the start is `gens0[p]`, and its generation `g`
/// began at memory `start(p, g)`.
pub struct Timeline {
    pub at: spec_fn(PartitionId, int) -> int,
    pub n: spec_fn(PartitionId) -> int,
    pub n2: spec_fn(PartitionId) -> int,
    pub kept: spec_fn(PartitionId) -> bool,
    pub gens0: Map<nat, nat>,
    pub start: spec_fn(PartitionId, nat) -> int,
}

impl Timeline {
    /// The memories of partition `p`'s EPT current at a trace's steps.
    pub open spec fn at_of(self, p: PartitionId) -> spec_fn(int) -> int {
        |j: int| (self.at)(p, j)
    }

    /// Whether trace `tr` keeps to the timeline: each kept partition's memories only follow one
    /// another, and a check of a kept partition reads a generation that's at least the one at the
    /// hold's start and began at or before the memory current then.
    pub open spec fn ok(self, tr: CpuTrace) -> bool {
        &&& forall|p: PartitionId, j: int|
            (self.kept)(p) && 0 <= j < tr.len ==> (self.n)(p) <= #[trigger] (self.at)(p, j) <= (
            self.n2)(p)
        &&& forall|p: PartitionId, i: int, j: int|
            #![trigger (self.at)(p, i), (self.at)(p, j)]
            (self.kept)(p) && 0 <= i <= j < tr.len ==> (self.at)(p, i) <= (self.at)(p, j)
        &&& forall|j: int|
            #![trigger (tr.steps)(j)]
            0 <= j < tr.len ==> match (tr.steps)(j) {
                CpuStep::Check { q, g } => (self.kept)(q) ==> self.gens0[q] <= g && (self.start)(
                    q,
                    g,
                ) <= (self.at)(q, j),
                _ => true,
            }
    }
}

/// A step keeps the cache's tags paired, and the pair of the partition that the CPU runs.
proof fn lemma_step_tags(
    step: CpuStep,
    l: Local,
    l2: Local,
    tlb: TlbState,
    tlb2: TlbState,
    pm: PhysMem,
    caps: EptCaps,
    ctx: TlbContext,
    eptp: spec_fn(PartitionId) -> u64,
)
    requires
        cpu_step(step, l, l2, tlb, tlb2, pm, caps, ctx, eptp),
        tags_paired::<EptCache>(l, tlb, eptp),
        runs_paired(l),
    ensures
        tags_paired::<EptCache>(l2, tlb2, eptp),
        runs_paired(l2),
{
    match step {
        CpuStep::Fill => {
            if let Phase::Inside { p: q } = l.phase {
                // The fill's mapping is tagged with q's EPTRTA, and the CPU holds a pair of q.
                assert(paired::<EptCache>(l, eptp, eptrta(eptp(q)))) by {
                    assert(l.tlb.contains((q, l.flushed_gen(q))));
                }
                assert forall|c: GuestPhysCached| #[trigger]
                    tlb2.guest_phys.contains(c) implies paired::<EptCache>(l2, eptp, c.eptrta) by {
                    if !tlb.guest_phys.contains(c) {
                        assert(c.eptrta == eptrta(ctx.eptp));
                    }
                }
                assert forall|m: CombinedCached| #[trigger]
                    tlb2.combined.contains(m) implies paired::<EptCache>(l2, eptp, m.eptrta) by {
                    if !tlb.combined.contains(m) {
                        assert(m.eptrta == eptrta(ctx.eptp));
                    }
                }
            }
        },
        CpuStep::Evict => {
            assert forall|c: GuestPhysCached| #[trigger]
                tlb2.guest_phys.contains(c) implies paired::<EptCache>(l2, eptp, c.eptrta) by {
                assert(tlb.guest_phys.contains(c));
            }
            assert forall|m: CombinedCached| #[trigger] tlb2.combined.contains(m) implies paired::<
                EptCache,
            >(l2, eptp, m.eptrta) by {
                assert(tlb.combined.contains(m));
            }
        },
        CpuStep::Flush { q, g, kind } => {
            // INVEPT for q's EPT pointer leaves nothing tagged with q's EPTRTA, so what's left is
            // tagged with another partition's, whose pairs the flush keeps.
            assert forall|c: GuestPhysCached| #[trigger]
                tlb2.guest_phys.contains(c) implies paired::<EptCache>(l2, eptp, c.eptrta) by {
                assert(tlb.guest_phys.contains(c));
                assert(paired::<EptCache>(l, eptp, c.eptrta));
                let (r, t) = choose|r: PartitionId, t: nat| #[trigger]
                    l.tlb.contains((r, t)) && eptrta(eptp(r)) == c.eptrta;
                assert(l2.tlb.contains((r, t)));
            }
            assert forall|m: CombinedCached| #[trigger] tlb2.combined.contains(m) implies paired::<
                EptCache,
            >(l2, eptp, m.eptrta) by {
                assert(tlb.combined.contains(m));
                assert(paired::<EptCache>(l, eptp, m.eptrta));
                let (r, t) = choose|r: PartitionId, t: nat| #[trigger]
                    l.tlb.contains((r, t)) && eptrta(eptp(r)) == m.eptrta;
                assert(l2.tlb.contains((r, t)));
            }
        },
        CpuStep::Purge => {
            if let Phase::Inside { p } = l.phase {
                assert(l2.tlb.contains((p, l2.flushed_gen(p))));
            }
        },
        _ => {
            lemma_paired_more::<EptCache>(l, l2, tlb, eptp);
        },
    }
}

/// Every mapping that a CPU caches stays tagged with a partition that it holds a pair of, through
/// the first `j` steps of its trace through a hold.
pub proof fn lemma_hold_tags(tr: CpuTrace, caps: EptCaps, eptp: spec_fn(PartitionId) -> u64, j: int)
    requires
        tr.ok(caps, eptp),
        tags_paired::<EptCache>((tr.ls)(0), (tr.tlbs)(0), eptp),
        runs_paired((tr.ls)(0)),
        0 <= j <= tr.len,
    ensures
        tags_paired::<EptCache>((tr.ls)(j), (tr.tlbs)(j), eptp),
        runs_paired((tr.ls)(j)),
    decreases j,
{
    if j > 0 {
        lemma_hold_tags(tr, caps, eptp, j - 1);
        let i = j - 1;
        assert(tr.step(caps, eptp, i));
        assert((tr.ls)(i + 1) == (tr.ls)(j) && (tr.tlbs)(i + 1) == (tr.tlbs)(j));
        lemma_step_tags(
            (tr.steps)(i),
            (tr.ls)(i),
            (tr.ls)(j),
            (tr.tlbs)(i),
            (tr.tlbs)(j),
            (tr.pm)(i),
            caps,
            (tr.ctx)(i),
            eptp,
        );
    }
}

} // verus!
