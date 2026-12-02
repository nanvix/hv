// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::hypercall::partition::{default_msrs, default_props};
use hv_spec::prim::*;
use hv_spec::state::{Cpu, Partition, Policy, State};
use vstd::prelude::*;

use super::*;
use crate::ports::spec::{invalidated, pool_of};

verus! {

impl View for Phase {
    type V = hv_spec::state::Phase;

    open spec fn view(&self) -> hv_spec::state::Phase {
        match *self {
            Phase::Setup => hv_spec::state::Phase::Setup,
            Phase::Finalized => hv_spec::state::Phase::Finalized,
        }
    }
}

/// What v0 has of the components that no partition or memory call creates: device domains
/// only of the root, no interrupt routes, and no run pages of the root's VPs.
pub open spec fn v0(s: State) -> bool {
    &&& forall|d: DomainId| #[trigger] s.domains.contains_key(d) ==> s.domains[d].owner == ROOT
    &&& s.routes.is_empty()
    &&& s.partitions.contains_key(ROOT) ==> forall|i: VpIndex| #[trigger]
        s.partitions[ROOT].vps.contains_key(i) ==> s.partitions[ROOT].vps[i].run_page.is_empty()
}

/// `post` is `pre` once hv moved pool frames between the free pool and the metadata of live
/// partitions (hv-spec's `PoolTake` and `PoolRelease` steps).
pub open spec fn pool_moves(pre: State, post: State) -> bool {
    &&& post == State { frames: post.frames, ..pre }
    &&& post.frames.dom() == pre.frames.dom()
    &&& forall|f: Frame|
        #![trigger post.frames[f]]
        post.frames.contains_key(f) && post.frames[f] != pre.frames[f] ==> {
            &&& pre.frames[f] is HvPool
            &&& post.frames[f] is HvPool
            &&& pre.frames[f]->user is Some ==> pre.partitions.contains_key(pre.frames[f]->user->0)
            &&& post.frames[f]->user is Some ==> pre.partitions.contains_key(
                post.frames[f]->user->0,
            )
        }
}

impl<A: AddressSpace, S: Shootdown> Partitions<A, S> {
    /// Partition `p` is a child in the table.
    pub open(super) spec fn live(&self, p: PartitionId) -> bool {
        0 < p < self.children@.len() && self.children@[p as int] is Some
    }

    pub open(super) spec fn child(&self, p: PartitionId) -> Child<A> {
        self.children@[p as int]->0
    }

    /// The pool frames that hold partition `p`'s metadata: its address space's tables.
    pub open(super) spec fn metadata(&self, p: PartitionId) -> Set<Frame> {
        if self.live(p) {
            self.child(p).space.tables()
        } else {
            Set::empty()
        }
    }

    /// The table's invariant: the root's slot is empty, every child's address space is well
    /// formed, and the pool frames that hold metadata are exactly the children's tables.
    pub open(super) spec fn wf(&self) -> bool {
        &&& self.frames.wf()
        &&& 1 <= self.children@.len() <= PARTITIONS
        &&& self.children@[0] is None
        &&& forall|p: PartitionId| #[trigger] self.live(p) ==> self.child(p).space.wf()
        &&& forall|p: PartitionId| #[trigger] pool_of(self.frames@, p) == self.metadata(p)
    }

    /// Child `p` as hv-spec sees it. Its properties and MSR policy are the defaults until hv
    /// implements the calls that change them, and it has no VPs until hv implements CreateVp.
    pub open(super) spec fn child_view(&self, p: PartitionId) -> Partition {
        let c = self.child(p);
        Partition {
            phase: c.phase@,
            props: default_props(),
            policy: Policy { msrs: default_msrs() },
            aspace: c.space.view(),
            large: Set::empty(),
            vps: Map::empty(),
            ept_gen: c.generation as nat,
        }
    }

    /// The table refines `s` between calls: it's well formed, its parts are `s`'s, and no
    /// invalidation is pending.
    pub open spec fn refines(&self, s: State) -> bool {
        &&& self.wf()
        &&& self.represents(s)
        &&& s.cpus == self.cpus_now()
        &&& self.quiet()
    }

    /// The table refines `s` between two reps of a VMCALL execution: `s`'s CPUs are as they will
    /// be once the invalidation that the reps left pending is done, which `end_reps` does before
    /// the call returns.
    pub open spec fn refines_reps(&self, s: State) -> bool {
        &&& self.wf()
        &&& self.represents(s)
        &&& s.cpus == self.cpus_view()
    }

    /// The CPUs as they are.
    pub open(super) spec fn cpus_now(&self) -> Map<CpuId, Cpu> {
        self.cpus.cpus()
    }

    /// The CPUs once the pending invalidation is done.
    pub open(super) spec fn cpus_view(&self) -> Map<CpuId, Cpu> {
        match self.pending {
            Some((p, generation)) => invalidated(self.cpus.cpus(), p as nat, generation as nat),
            None => self.cpus.cpus(),
        }
    }

    /// No invalidation is pending.
    pub open(super) spec fn quiet(&self) -> bool {
        self.pending is None
    }

    /// The table's frames, children, and last generation are `s`'s, and `s` has v0's shape. The
    /// root's address space, VPs, and properties are other components'.
    pub open(super) spec fn represents(&self, s: State) -> bool {
        &&& s.frames == self.frames@
        &&& s.last_gen == self.generation as nat
        &&& s.partitions.contains_key(ROOT)
        &&& forall|p: PartitionId|
            p != ROOT ==> (#[trigger] s.partitions.contains_key(p) <==> self.live(p))
        &&& forall|p: PartitionId| #[trigger] self.live(p) ==> s.partitions[p] == self.child_view(p)
        &&& v0(s)
    }
}

} // verus!
