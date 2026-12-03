// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What GetStats reports of the partitions and the pool (hv-abi's `HvStats` and
//! `PartitionStats`). Nothing specifies the values. Only whether a partition is a child matters:
//! a call on anything else fails. A child's counts come from counters that its memory calls keep.

use super::*;

#[cfg(verus_keep_ghost)]
pub(super) mod proofs;
#[cfg(test)]
mod tests;

verus! {

/// What GetStats reports of hv: the children, and the pool's frames, all of them and the free
/// ones.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Counts {
    pub partitions: u64,
    pub pool_frames: u64,
    pub pool_free: u64,
}

/// What GetStats reports of a child: its VPs, the guest pages that its memory maps (a large
/// mapping maps 512), and the pool frames that hold its metadata.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PartitionCounts {
    pub vps: u32,
    pub mapped_pages: u64,
    pub pool_frames: u64,
}

/// `count`, plus `up`, minus `down`, saturating at the ends rather than wrapping.
pub(super) fn adjust(count: u64, up: u64, down: u64) -> (r: u64)
    ensures
        count + up <= u64::MAX && down <= count + up ==> r == count + up - down,
{
    count.saturating_add(up).saturating_sub(down)
}

/// The pool frames that hold metadata, which a child's table count follows across a change.
pub(super) fn used(frames: &Frames) -> (n: u64)
    requires
        frames.wf(),
    ensures
        n == hv_mm::frames::spec::used(frames@).len(),
{
    frames.used_len() as u64
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// Moves child `i`'s counts: `up` more mapped pages and `down` fewer, and its tables by the
    /// pool frames that hold metadata now, against `then`, before its change. Nothing that the
    /// refinement reads changes (`proofs::lemma_counted`).
    pub(super) fn count(&mut self, i: usize, up: u64, down: u64, then: u64)
        requires
            old(self).frames.wf(),
        ensures
            final(self).frames == old(self).frames,
            final(self).root == old(self).root,
            final(self).cpus == old(self).cpus,
            final(self).pending == old(self).pending,
            final(self).vps == old(self).vps,
            final(self).quarantine == old(self).quarantine,
            final(self).history == old(self).history,
            final(self).from == old(self).from,
            final(self).root_flushed == old(self).root_flushed,
            final(self).children@.len() == old(self).children@.len(),
            forall|q: int|
                0 <= q < old(self).children@.len() ==> (#[trigger] final(self).children@[q] is Some
                    <==> old(self).children@[q] is Some),
            forall|q: int|
                0 <= q < old(self).children@.len() && old(self).children@[q] is Some ==> {
                    &&& (#[trigger] final(self).children@[q])->0.phase == old(
                        self,
                    ).children@[q]->0.phase
                    &&& final(self).children@[q]->0.space == old(self).children@[q]->0.space
                    &&& final(self).children@[q]->0.tsc_offset == old(
                        self,
                    ).children@[q]->0.tsc_offset
                },
    {
        if i < self.children.len() {
            let now = used(&self.frames);
            if let Some(mut child) = self.children[i].take() {
                child.tables = adjust(child.tables, now, then);
                child.mapped = adjust(child.mapped, up, down);
                self.children[i] = Some(child);
            }
        }
    }

    /// hv's counts: the children, and the pool's frames, all of them and the free ones.
    pub fn counts(&self) -> (counts: Counts)
        requires
            self.wf(),
    {
        let mut partitions: u64 = 0;
        let mut i: usize = 1;
        while i < self.children.len()
            invariant
                1 <= i <= self.children.len(),
                partitions < i,
            decreases self.children.len() - i,
        {
            if self.children[i].is_some() {
                partitions += 1;
            }
            i += 1;
        }
        let free = self.frames.free_len() as u64;
        let used = self.frames.used_len() as u64;
        Counts { partitions, pool_frames: adjust(free, used, 0), pool_free: free }
    }

    /// Child `p`'s counts, or `None` if `p` isn't a child. Its VPs are other components'.
    pub fn partition_counts(&self, p: u64) -> (counts: Option<PartitionCounts>)
        requires
            self.wf(),
        ensures
            forall|s: State|
                #![trigger self.refines(s)]
                self.refines(s) ==> (counts is Some <==> s.is_child(p as nat)),
    {
        let i = self.slot(p)?;
        let child = self.child_at(i);
        Some(PartitionCounts { vps: 0, mapped_pages: child.mapped, pool_frames: child.tables })
    }
}

} // verus!
