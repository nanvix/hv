// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Selecting the directory CPUs to rearm after a partition's TSC offset changes.

#[cfg(verus_only)]
use super::MAX_VPS;
use super::protocol::RunProtocol;
use super::slot::Slot;
use super::{Directory, Records};
use crate::apic::history::LocalHistory;
use alloc::vec::Vec;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(verus_only)]
use spec::{exact, from_slot};

verus! {

/// The CPUs observed by the selector, erased at the host boundary.
pub type RearmCpus = Ghost<ISet<nat>>;

/// Two distinct reads: the slot word, then the APIC history under the read lock if it ran.
pub ghost struct Sample<R, M: Records<R>> {
    pub word: RunProtocol::word<R, M>,
    pub apic: Option<LocalHistory::history>,
}

impl<R, M: Records<R>> Slot<R, M> {
    fn rearm_target(&self) -> (r: (Option<u64>, Ghost<Sample<R, M>>))
        ensures
            from_slot(r.1@, self.instance_id(), self.key(), self.apic_id(), self.cpus()),
            match r.0 {
                Some(c) => c < self.cpus() && r.1@.target() == Some(c as nat),
                None => r.1@.target() is None,
            },
    {
        let (runner, _word) = self.observe_runner();
        let Some(cpu) = runner else {
            return (None, Ghost(Sample { word: _word@, apic: None }));
        };
        let (lock, _history) = self.local();
        let hold = lock.acquire_read();
        let cell = hold.borrow();
        let tracked entry = _history.borrow().observe(cell.clock.borrow());
        let stage_b = cell.local.is_some();
        hold.release_read();
        (
            if stage_b {
                Some(cpu)
            } else {
                None
            },
            Ghost(Sample { word: _word@, apic: Some(entry) }),
        )
    }
}

impl<R, M: Records<R>> Directory<R, M> {
    #[allow(clippy::manual_div_ceil, reason = "Verus has no specification for u64::div_ceil")]
    pub(crate) fn rearm_word_count(&self) -> (n: usize)
        requires
            self.cpus() <= super::slot::MAX_CPUS,
        ensures
            n == (self.cpus() + 63) / 64,
    {
        ((self.cpu_count() + 63) / 64) as usize
    }

    /// Fill the caller's reusable mask from one pass over this partition's slots. A run can
    /// end after its CPU was observed; the mask describes the reads, not a partition snapshot.
    pub(crate) fn rearm_targets(&self, p: u64, top: u32, words: &mut Vec<u64>) -> (log: Ghost<
        Seq<Sample<R, M>>,
    >)
        requires
            self.wf(),
            p < self.len(),
            top <= MAX_VPS,
            self.cpus() <= super::slot::MAX_CPUS,
        ensures
            final(words)@.len() == (self.cpus() + 63) / 64,
            log@.len() == top,
            self.rearm_samples(p, log@),
            exact(final(words)@, log@),
    {
        let n = self.rearm_word_count();
        words.clear();
        while words.len() < n
            invariant
                words.len() <= n,
                forall|k: int| 0 <= k < words.len() ==> #[trigger] words@[k] == 0,
            decreases n - words.len(),
        {
            words.push(0);
        }
        let ghost mut seen: Seq<Sample<R, M>> = Seq::empty();
        proof {
            proofs::lemma_empty::<R, M>(words@);
        }
        let mut i: u32 = 0;
        while i < top
            invariant
                self.wf(),
                p < self.len(),
                i <= top <= MAX_VPS,
                words@.len() == (self.cpus() + 63) / 64,
                self.cpus() <= words@.len() * 64,
                seen.len() == i,
                self.rearm_samples(p, seen),
                exact(words@, seen),
            decreases top - i,
        {
            let (target, _sample) = self.slot(p, i as u64).rearm_target();
            let ghost before = words@;
            if let Some(cpu) = target {
                let k = (cpu / 64) as usize;
                let word = words[k] | (1u64 << (cpu % 64));
                words.set(k, word);
            }
            proof {
                proofs::lemma_append(before, words@, seen, _sample@, target);
                seen = seen.push(_sample@);
            }
            i += 1;
        }
        Ghost(seen)
    }
}

} // verus!
