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
            super::o1::call::kept(*final(self), *old(self)),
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
        // Each of the root's two generations starts at its EPT's memory when it comes; neither
        // half changes the root's translations.

        self.history = Ghost(
            self.history@.insert((ROOT, self.generation(ROOT)), self.root.ept.view()),
        );
        self.from = Ghost(
            started(
                self.from@,
                ROOT,
                before.generation(ROOT) + 1,
                self.generation(ROOT),
                (self.root.ept.memories().len() - 1) as nat,
            ),
        );
        let ghost mid = *self;
        proof {
            super::coverage::lemma_covers_root_bump(before, mid);
            super::o1::table::lemma_discs_root(before, mid);
            super::o1::release::lemma_unreached_kept(before, mid);
            super::o1::drops::lemma_drops_root(before, mid);
            super::o1::call::lemma_kept_root(before, mid);
        }
        let r = match split {
            Ok(_) => Ok(self.root.ept.retype_mtrrs(new)),
            Err(e) => Err(e),
        };
        let ghost typed = *self;
        proof {
            if split is Ok {
                super::coverage::lemma_covers_root_same(mid, typed);
                super::o1::table::lemma_discs_root(mid, typed);
                super::o1::drops::lemma_drops_root(mid, typed);
            } else {
                super::coverage::lemma_covers_kept(mid, typed);
                super::o1::table::lemma_discs_kept(mid, typed);
                super::o1::drops::lemma_drops_kept(mid, typed);
            }
            super::o1::release::lemma_unreached_kept(mid, typed);
            super::o1::call::lemma_kept_root(mid, typed);
        }
        self.cpus.bump(0);
        self.cpus.wait(0);
        // Every CPU that runs the root has flushed it at its last generation.
        self.root_flushed = Ghost(self.generation(ROOT));
        self.history = Ghost(
            self.history@.insert((ROOT, self.generation(ROOT)), self.root.ept.view()),
        );
        self.from = Ghost(
            started(
                self.from@,
                ROOT,
                typed.generation(ROOT) + 1,
                self.generation(ROOT),
                (self.root.ept.memories().len() - 1) as nat,
            ),
        );
        proof {
            super::coverage::lemma_unwritten(
                self.root.ept.memories(),
                typed.root.ept.view(),
                self.root.ept.view(),
            );
            super::coverage::lemma_covers_root_bump(typed, *self);
            super::o1::table::lemma_discs_root(typed, *self);
            super::o1::release::lemma_unreached_kept(typed, *self);
            super::o1::drops::lemma_drops_kept(typed, *self);
            super::proofs::lemma_quarantine_kept(before, *self);
            super::pool_side::lemma_hidden_retyped(before, *self);
            proofs::lemma_retyped(before, *self, pre);
            super::o1::call::lemma_kept_root(typed, *self);
            super::o1::call::lemma_kept_trans(typed, mid, before);
            super::o1::call::lemma_kept_trans(*self, typed, before);
        }
        (r, Ghost(retyped(pre)))
    }
}

} // verus!
