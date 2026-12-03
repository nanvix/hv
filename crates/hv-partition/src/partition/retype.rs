// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's MTRRs (§4.3): the memory types of the root's EPT follow them. root-vmx's MTRR
//! handlers keep no other copy of them: they read and write them here, under the table's lock.
//! Each write invalidates the root on every CPU that runs it, twice: once after the large pages
//! that the new types cut are split, and once after the types change.

use super::*;
use crate::ports::NoMemory;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(test)]
mod tests;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// The root's MTRR values, which the memory types of its EPT follow.
    pub fn root_mtrrs(&self) -> (mtrrs: &E::Mtrrs)
        requires
            self.wf(),
        ensures
            *mtrrs == self.mtrrs(),
    {
        self.root.ept.current_mtrrs()
    }

    /// The root's MTRRs take values `new`, and the root's frames, the hidden ones included, their
    /// memory types; returns whether a type changed. Every call invalidates the root twice, as
    /// hv-spec's `retyped` does, whatever its outcome:
    /// - First, the large pages that the new types cut are split, keeping their types, and every
    ///   CPU that runs the root drops its large translations before a type changes; no CPU may
    ///   hold a large translation and a smaller one of another type for one frame. It does so
    ///   even when this call split nothing: a deposit that failed may have split pages without an
    ///   invalidation, so CPUs may still cache large translations that the new types cut.
    /// - Then the types change, and every CPU that runs the root flushes them before this
    ///   returns. The other CPUs flush them when they next enter the root.
    ///
    /// The splits take tables from hv's own memory. When there aren't enough, the MTRRs and the
    /// types stay as they were, and the root's write should fail.
    pub fn retype_root(&mut self, new: &E::Mtrrs, Ghost(pre): Ghost<State>) -> (r: (
        Result<bool, NoMemory>,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre),
        ensures
            final(self).refines(r.1@),
            r.1@ == retyped(pre),
            match r.0 {
                Ok(_) => final(self).mtrrs() == *new,
                Err(_) => final(self).mtrrs() == old(self).mtrrs(),
            },
    {
        let ghost before = *self;
        let split = self.root.ept.split_mtrrs(new);
        self.cpus.bump(0);
        if split.is_ok() {
            self.cpus.wait(0);
        }
        let r = match split {
            Ok(_) => Ok(self.root.ept.retype_mtrrs(new)),
            Err(e) => Err(e),
        };
        self.cpus.bump(0);
        self.cpus.wait(0);
        proof {
            super::proofs::lemma_caches_kept(before, *self);
            proofs::lemma_retyped(before, *self, pre);
        }
        (r, Ghost(retyped(pre)))
    }
}

} // verus!
