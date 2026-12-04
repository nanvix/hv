// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What GetStats reports of the partitions and the pool (hv-abi's `HvStats` and
//! `PartitionStats`), and of the frame table (hv-abi's `FrameStats`). hv-abi fixes none of the
//! values, and a call on anything but a child fails. A child's counts are its address space's
//! (`spec::counted_child`), which its memory calls keep: the guest frames that it maps, which its
//! view holds, and the pool frames that hold its tables. So what Stats says of a child depends
//! only on its view and on the pool (T6).

use super::*;
use hv_mm::frames::Census;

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
/// mapping maps 512), and the pool frames that hold its address space's tables. Its VPs' records
/// are pool frames that hold its metadata too; they join `pool_frames` once the VP port counts
/// them.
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

/// A child's table count `count`, from before a change of its tables, once the pool frames that
/// hold metadata went from `then` to `now`: the change moved only the child's own frames, so `now`
/// still counts the `then - count` frames of the others.
pub(super) fn retable(count: u64, now: u64, then: u64) -> (r: u64)
    ensures
        count <= then && then - count <= now ==> r == now - (then - count),
{
    now.saturating_sub(then.saturating_sub(count))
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

    /// The frame table's census: how many of its frames each owner holds, in constant time.
    pub fn census(&self) -> (census: Census)
        requires
            self.wf(),
        ensures
            census.frames == census.hv + census.root + census.shared + census.pool_free
                + census.pool_used + census.reserved,
    {
        self.frames.census()
    }

    /// Child `p`'s counts, or `None` if `p` isn't a child: the guest frames that its address space
    /// maps, which `p`'s view holds, and the pool frames that hold its tables. Its VPs are other
    /// components'.
    pub fn partition_counts(&self, p: u64) -> (counts: Option<PartitionCounts>)
        requires
            self.wf(),
        ensures
            forall|s: State|
                #![trigger self.refines(s)]
                self.refines(s) ==> {
                    &&& counts is Some <==> s.is_child(p as nat)
                    &&& counts matches Some(c) ==> c.mapped_pages == s.aspace(p as nat).len()
                },
            counts matches Some(c) ==> c.pool_frames == self.table_frames(p as nat).len(),
    {
        let i = self.slot(p)?;
        let child = self.child_at(i);
        proof {
            proofs::lemma_counted_slot(*self, p as nat);
            proofs::lemma_counts(self.child(p as nat));
        }
        Some(PartitionCounts { vps: 0, mapped_pages: child.mapped, pool_frames: child.tables })
    }
}

} // verus!
