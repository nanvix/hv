// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What GetStats reports of the partitions, the pool, and the VPs (hv-abi's `HvStats`,
//! `PartitionStats`, and `VpStats`), and of the frame table (hv-abi's `FrameStats`). hv-abi fixes
//! none of the values, and a call on anything but a child, or on a VP that it doesn't have, fails.
//! A child's counts are its address space's (`spec::counted_child`), which its memory calls keep:
//! the guest frames that it maps, which its view holds, and the pool frames that hold its tables.
//! So what Stats says of a child's memory depends only on its view and on the pool (T6). The VP
//! directory counts the child's VPs, their dispatches, and interrupt destinations that named no VP.

use super::*;
use hv_abi_verus::diag::VpStats;
#[cfg(verus_only)]
use hv_hypercall::handler::spec::{children, owned, pool, shared};
use hv_mm::frames::Census;
#[cfg(verus_only)]
use hv_spec::prim::VpRef;
#[cfg(verus_only)]
use hv_spec::state::FrameState;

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

/// What GetStats reports of a child: its VPs, mapped guest pages (512 for a large mapping),
/// pool frames holding its tables and VP records, and VMM interrupts that named no VP.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PartitionCounts {
    pub vps: u32,
    pub mapped_pages: u64,
    pub pool_frames: u64,
    pub empty_destinations: u64,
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
    /// The children below `i`.
    pub(super) open spec fn live_below(&self, i: nat) -> Set<PartitionId> {
        Set::<nat>::range(0, i).filter(|p: PartitionId| self.live(p))
    }

    /// hv's counts: the children, and the pool's frames, all of them and the free ones.
    pub fn counts(&self) -> (counts: Counts)
        requires
            self.wf(),
        ensures
            forall|s: State|
                #![trigger self.refines(s)]
                self.refines(s) ==> {
                    &&& counts.partitions == children(s).len()
                    &&& counts.pool_frames == pool(s).len()
                    &&& counts.pool_free == owned(s, FrameState::HvPool { user: None }).len()
                },
    {
        let mut partitions: u64 = 0;
        let mut i: usize = 1;
        proof {
            vstd::set_lib::range_set_properties::<nat>(0, 1);
            assert(self.live_below(1) =~= Set::empty());
        }
        while i < self.children.len()
            invariant
                1 <= i <= self.children.len(),
                partitions < i,
                partitions == self.live_below(i as nat).len(),
            decreases self.children.len() - i,
        {
            proof {
                vstd::set_lib::range_set_properties::<nat>(0, i as nat);
                vstd::set_lib::range_set_properties::<nat>(0, (i + 1) as nat);
                let (below, next) = (self.live_below(i as nat), self.live_below((i + 1) as nat));
                if self.live(i as nat) {
                    assert(next =~= below.insert(i as nat));
                } else {
                    assert(next =~= below);
                }
            }
            if self.children[i].is_some() {
                partitions += 1;
            }
            i += 1;
        }
        let census = self.frames.census();
        proof {
            hv_mm::frames::proofs::lemma_pool_conserved(self.frames);
            vstd::set_lib::range_set_properties::<nat>(0, i as nat);
            assert forall|s: State| #[trigger] self.refines(s) implies children(s)
                == self.live_below(i as nat) by {
                assert(children(s) =~= self.live_below(i as nat));
            }
            assert forall|s: State| #[trigger] self.refines(s) implies proofs::classes(s) by {
                proofs::lemma_classes(s);
            }
        }
        Counts {
            partitions,
            pool_frames: census.pool_free + census.pool_used,
            pool_free: census.pool_free,
        }
    }

    /// The frame table's census: how many of its frames each owner holds, in constant time.
    pub fn census(&self) -> (census: Census)
        requires
            self.wf(),
        ensures
            census.frames == census.hv + census.root + census.shared + census.pool_free
                + census.pool_used + census.reserved,
            forall|s: State|
                #![trigger self.refines(s)]
                self.refines(s) ==> {
                    &&& census.frames == s.frames.dom().len()
                    &&& census.hv == owned(s, FrameState::Hv).len()
                    &&& census.root == owned(s, FrameState::Root).len()
                    &&& census.shared == shared(s).len()
                    &&& census.pool_free == owned(s, FrameState::HvPool { user: None }).len()
                    &&& census.pool_used == hv_hypercall::handler::spec::used(s).len()
                    &&& census.reserved == owned(s, FrameState::Reserved).len()
                },
    {
        let census = self.frames.census();
        proof {
            assert forall|s: State| #[trigger] self.refines(s) implies proofs::classes(s) by {
                proofs::lemma_classes(s);
            }
        }
        census
    }

    /// Child `p`'s counts, or `None` if `p` isn't a child: its VPs, the guest frames that its
    /// address space maps, which `p`'s view holds, and the pool frames that hold its metadata: its
    /// tables and its VPs' records, which the table keeps disjoint.
    pub fn partition_counts(&self, p: u64) -> (counts: Option<PartitionCounts>)
        requires
            self.wf(),
        ensures
            forall|s: State|
                #![trigger self.refines(s)]
                self.refines(s) ==> {
                    &&& counts is Some <==> s.is_child(p as nat)
                    &&& counts matches Some(c) ==> {
                        &&& c.vps == s.partitions[p as nat].vps.len()
                        &&& c.mapped_pages == s.aspace(p as nat).len()
                        &&& c.pool_frames == owned(
                            s,
                            FrameState::HvPool { user: Some(p as nat) },
                        ).len()
                    }
                },
            counts matches Some(c) ==> c.pool_frames == self.metadata(p as nat).len(),
    {
        let i = self.slot(p)?;
        let child = self.child_at(i);
        proof {
            proofs::lemma_counted_slot(*self, p as nat);
            proofs::lemma_counts(self.child(p as nat));
            vstd::set_lib::lemma_set_disjoint_lens(
                self.child(p as nat).space.tables(),
                self.vps.metadata(p as nat),
            );
            hv_mm::frames::proofs::lemma_frames_bound(self.frames);
            vstd::set_lib::lemma_len_subset(pool_of(self.frames@, p as nat), self.frames@.dom());
            assert forall|s: State| #[trigger] self.refines(s) implies proofs::classes(s) by {
                proofs::lemma_classes(s);
            }
        }
        let (vps, frames) = (self.vps.vp_count(i as u16), self.vps.vp_frames(i as u16));
        let pool_frames = adjust(child.tables, frames, 0);
        let empty_destinations = self.vps.empty_destinations(i as u16);
        Some(PartitionCounts { vps, mapped_pages: child.mapped, pool_frames, empty_destinations })
    }

    /// The counters of VP `vp` of child `p`, or why there are none: `p` isn't a child, or has no
    /// such VP. A dispatch may change them meanwhile, so the call holds no VP.
    pub fn vp_counts(&self, p: u64, vp: u32, _pre: Ghost<State>) -> (r: Result<VpStats, Error>)
        requires
            self.refines(_pre@),
        ensures
            ({
                let v = VpRef { partition: p as nat, index: vp as nat };
                match r {
                    Ok(_) => _pre@.is_child(p as nat) && _pre@.has_vp(v),
                    Err(Error::Invalid(Reason::Partition)) => !_pre@.is_child(p as nat),
                    Err(Error::Invalid(Reason::VpIndex)) => _pre@.is_child(p as nat)
                        && !_pre@.has_vp(v),
                    _ => false,
                }
            }),
    {
        let i = match self.slot(p) {
            Some(i) => i,
            None => return Err(Error::Invalid(Reason::Partition)),
        };
        proof {
            assert(_pre@.partitions[p as nat] == self.child_view(p as nat));
        }
        if !self.vps.exists(i as u16, vp) {
            return Err(Error::Invalid(Reason::VpIndex));
        }
        Ok(self.vps.stats(i as u16, vp))
    }
}

} // verus!
