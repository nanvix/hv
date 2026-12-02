// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Helpers for the memory reps: dropping a frame's translations, and the invalidation that
//! follows a removed translation.
use vstd::prelude::*;

use super::*;

verus! {

/// `m` without its translations to frame `f`.
pub open spec fn drop_frame(m: Map<Gfn, Mapping>, f: Frame) -> Map<Gfn, Mapping> {
    m.restrict(m.dom().filter(|g: Gfn| m[g].frame != f))
}

impl State {
    /// The CPUs once partition `p` gets the next generation after losing translations: every
    /// CPU running `p` flushes now (the NMI kick and ack), and the others when they next enter
    /// `p` (§4.5).
    #[verifier::inline]
    pub open spec fn invalidated(self, p: PartitionId) -> Map<CpuId, Cpu> {
        Map::new(
            self.cpus.dom(),
            |c: CpuId|
                if self.running(c).partition == p {
                    self.cpus[c].flush(p, self.last_gen + 1)
                } else {
                    self.cpus[c]
                },
        )
    }

    /// This state once partition `p` gets address space `aspace`, after losing translations:
    /// `p` gets the next generation, and the CPUs are invalidated.
    #[verifier::inline]
    pub open spec fn shrunk(self, p: PartitionId, aspace: Map<Gfn, Mapping>) -> State {
        State {
            partitions: self.partitions.insert(
                p,
                Partition { aspace, ept_gen: self.last_gen + 1, ..self.partitions[p] },
            ),
            cpus: self.invalidated(p),
            last_gen: self.last_gen + 1,
            ..self
        }
    }
}

} // verus!
