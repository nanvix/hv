// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the protocol's states mean: a CPU's word, flushes, and freshness, and the invariants of
//! a CPU's state and of the operations in progress.

use vstd::prelude::*;

use super::{Local, Op, Phase, Word};

verus! {

impl Phase {
    /// The partition that the CPU dispatches, if any.
    pub open spec fn partition(self) -> Option<nat> {
        match self {
            Phase::Idle => None,
            Phase::Published { p } => Some(p),
            Phase::Checked { p, .. } => Some(p),
            Phase::Inside { p } => Some(p),
        }
    }
}

impl Local {
    /// A CPU's state before it first dispatches.
    pub open spec fn idle() -> Local {
        Local { phase: Phase::Idle, flushed: Map::empty(), tlb: Set::empty(), purging: None }
    }

    /// Whether every partition in `cached`, those whose translations the processor may cache,
    /// is one whose translations the CPU's state says it may cache, under the generation that it
    /// flushed for the partition.
    pub open spec fn covers(self, cached: Set<nat>) -> bool {
        forall|q: nat| #[trigger] cached.contains(q) ==> self.tlb.contains((q, self.flushed_gen(q)))
    }

    /// The generation that the CPU last flushed for partition `p`, 0 if it never has.
    pub open spec fn flushed_gen(self, p: nat) -> nat {
        if self.flushed.contains_key(p) {
            self.flushed[p]
        } else {
            0
        }
    }

    /// The CPU's state once it flushes partition `p` at generation `g`: its TLB drops every
    /// translation of `p`.
    pub open spec fn flush(self, p: nat, g: nat) -> Local {
        Local {
            flushed: self.flushed.insert(p, g),
            tlb: self.tlb.filter(|e: (nat, nat)| e.0 != p),
            ..self
        }
    }

    /// The word that the CPU publishes in this state.
    pub open spec fn word(self) -> Word {
        match self.phase.partition() {
            Some(p) => Word { partition: Some(p), flushed: self.flushed_gen(p) },
            None => Word { partition: None, flushed: 0 },
        }
    }

    /// Whether the CPU runs partition `p`, or is about to: it has read p's generation.
    pub open spec fn runs(self, p: nat) -> bool {
        match self.phase {
            Phase::Checked { p: q, .. } => q == p,
            Phase::Inside { p: q } => q == p,
            _ => false,
        }
    }

    /// Whether the CPU caches no translation of partition `p`.
    pub open spec fn clean(self, p: nat) -> bool {
        forall|t: nat| !#[trigger] self.tlb.contains((p, t))
    }

    /// Whether the CPU can't use a translation of partition `p` from before generation `g`: if
    /// it has read p's generation, it read `g` or later or flushed `p` at `g` or later, and if it
    /// runs `p`, it flushed `p` at `g` or later.
    pub open spec fn fresh(self, p: nat, g: nat) -> bool {
        match self.phase {
            Phase::Checked { p: q, g: read } => q == p ==> read >= g || self.flushed_gen(p) >= g,
            Phase::Inside { p: q } => q == p ==> self.flushed_gen(p) >= g,
            _ => true,
        }
    }

    /// The CPU's TLB once it purges everything: only the translations of the partition that it
    /// runs, if any, which it caches again as it goes on running it, under the generation that it
    /// flushed for the partition.
    pub open spec fn purged(self) -> Set<(nat, nat)> {
        match self.phase {
            Phase::Inside { p } => Set::empty().insert((p, self.flushed_gen(p))),
            _ => Set::empty(),
        }
    }

    /// The invariant of a CPU's state, against the generations `gens` of the partition
    /// identifiers and the last generation issued, `last`. The CPU reads, runs, and caches
    /// translations of partition identifiers only. Its flushes are at generations that were
    /// issued, and that the partitions have had. It caches translations of a partition under the
    /// generation that it last flushed for the partition, since a flush drops the partition's
    /// pairs. While it runs a partition, it accounts for every translation of the partition that it
    /// caches as it runs, under that generation.
    pub open spec fn ok(self, gens: Map<nat, nat>, last: nat) -> bool {
        &&& match self.phase {
            Phase::Checked { p, g } => gens.contains_key(p) && self.flushed_gen(p) <= g <= gens[p],
            Phase::Inside { p } => gens.contains_key(p) && self.tlb.contains(
                (p, self.flushed_gen(p)),
            ),
            _ => true,
        }
        &&& forall|p: nat| #[trigger]
            self.flushed.contains_key(p) ==> self.flushed[p] <= last && (gens.contains_key(p)
                ==> self.flushed[p] <= gens[p])
        &&& forall|e: (nat, nat)| #[trigger]
            self.tlb.contains(e) ==> gens.contains_key(e.0) && e.1 == self.flushed_gen(e.0) && e.1
                <= gens[e.0]
    }
}

impl Op {
    /// The partition's generation, while it's live or in an unmap.
    pub open spec fn generation(self) -> nat {
        match self {
            Op::Live { generation } => generation,
            Op::Unmap { generation, .. } => generation,
            _ => 0,
        }
    }

    /// The purge round of the retirement in progress.
    pub open spec fn round(self) -> nat {
        match self {
            Op::Purging { round, .. } => round,
            _ => 0,
        }
    }

    /// The CPUs that the unmap or retirement in progress waits for.
    pub open spec fn waiting(self) -> Set<nat> {
        match self {
            Op::Unmap { waiting, .. } => waiting,
            Op::Closing { waiting } => waiting,
            Op::Purging { waiting, .. } => waiting,
            _ => Set::empty(),
        }
    }

    /// Whether the operation holds the partition's generation, `g`, while the partition is live
    /// or in an unmap.
    pub open spec fn ok(self, g: nat) -> bool {
        (self is Live || self is Unmap) ==> self.generation() == g
    }
}

} // verus!
