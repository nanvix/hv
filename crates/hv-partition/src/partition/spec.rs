// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::hypercall::partition::{default_msrs, default_props, property_valid};
use hv_spec::prim::*;
use hv_spec::state::{Cpu, Domain, IotlbEntry, Partition, Policy, State};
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

/// What v0 has of the components that no partition or memory call creates: one device domain,
/// the root's identity domain, no interrupt routes, and no run pages of the root's VPs.
pub open spec fn v0(s: State) -> bool {
    &&& s.domains.dom() == set![ROOT_DOMAIN]
    &&& s.routes.is_empty()
    &&& s.partitions.contains_key(ROOT) ==> forall|i: VpIndex| #[trigger]
        s.partitions[ROOT].vps.contains_key(i) ==> s.partitions[ROOT].vps[i].run_page.is_empty()
}

/// A partition's properties, with TSC offset `tsc_offset` if it's set.
pub open spec fn props(tsc_offset: Option<u64>) -> Map<nat, int> {
    match tsc_offset {
        Some(value) => default_props().insert(TSC_OFFSET as nat, value as int),
        None => default_props(),
    }
}

/// What hv-abi fixes about the partitions' properties: v0 has one property, the TSC offset, which
/// takes any 64-bit value and is 0 by default. hv-spec's ABI definitions imply it, so the calls
/// that need it take it as a precondition, which their caller discharges.
pub open spec fn abi_properties() -> bool {
    &&& default_props() == Map::<nat, int>::empty().insert(TSC_OFFSET as nat, 0)
    &&& forall|prop: nat, value: int| #[trigger]
        property_valid(prop, value) == (prop == TSC_OFFSET as nat && 0 <= value
            < 0x1_0000_0000_0000_0000)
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

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu> Partitions<A, S, E, I> {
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
    /// formed, the pool frames that hold metadata are exactly the children's tables, and the
    /// root's EPT and identity domain hid every pool frame, so that a withdrawal needs no memory.
    pub open(super) spec fn wf(&self) -> bool {
        &&& self.frames.wf()
        &&& 1 <= self.children@.len() <= PARTITIONS
        &&& self.children@[0] is None
        &&& forall|p: PartitionId| #[trigger] self.live(p) ==> self.child(p).space.wf()
        &&& forall|p: PartitionId| #[trigger] pool_of(self.frames@, p) == self.metadata(p)
        &&& self.root.ept.wf()
        &&& self.root.iommu.wf()
        &&& forall|f: Frame|
            #![trigger self.frames@[f]]
            self.frames@.contains_key(f) && self.frames@[f] is HvPool ==> self.hides(f)
        &&& !self.root.drain ==> self.root.undrained@.is_empty()
    }

    /// The root's EPT and identity domain hid frame `f`.
    pub open(super) spec fn hides(&self, f: Frame) -> bool {
        self.root.ept.hidden().contains(f) && self.root.iommu.hidden().contains(f)
    }

    /// Child `p` as hv-spec sees it. Its properties are the defaults, with the TSC offset that the
    /// VMM set, if any. Its MSR policy is the default until hv implements SetMsrPolicy, and it
    /// has no VPs until hv implements CreateVp.
    pub open(super) spec fn child_view(&self, p: PartitionId) -> Partition {
        let c = self.child(p);
        Partition {
            phase: c.phase@,
            props: props(c.tsc_offset),
            policy: Policy { msrs: default_msrs() },
            aspace: c.space.view(),
            large: Set::empty(),
            vps: Map::empty(),
            ept_gen: c.generation as nat,
        }
    }

    /// The table refines `s` between calls: it's well formed, its parts are `s`'s, and no
    /// invalidation or drain is pending.
    pub open spec fn refines(&self, s: State) -> bool {
        &&& self.wf()
        &&& self.represents(s)
        &&& s.cpus == self.cpus_now()
        &&& s.iotlb == self.iotlb_now()
        &&& self.quiet()
    }

    /// The table refines `s` between two reps of a VMCALL execution: `s`'s CPUs and IOTLBs are as
    /// they will be once the invalidation and the drain that the reps left pending are done,
    /// which `end_reps` does before the call returns.
    pub open spec fn refines_reps(&self, s: State) -> bool {
        &&& self.wf()
        &&& self.represents(s)
        &&& s.cpus == self.cpus_view()
        &&& s.iotlb == self.iotlb_view()
    }

    /// The CPUs as they are.
    pub open(super) spec fn cpus_now(&self) -> Map<CpuId, Cpu> {
        self.cpus.cpus()
    }

    /// What the IOTLBs cache.
    pub open(super) spec fn iotlb_now(&self) -> Set<IotlbEntry> {
        self.root.iommu.iotlb()
    }

    /// What the IOTLBs cache once the pending drain is done.
    pub open(super) spec fn iotlb_view(&self) -> Set<IotlbEntry> {
        self.root.iommu.iotlb().filter(
            |e: IotlbEntry| !self.root.undrained@.contains(e.mapping.frame),
        )
    }

    /// The CPUs once the pending invalidation is done.
    pub open(super) spec fn cpus_view(&self) -> Map<CpuId, Cpu> {
        match self.pending {
            Some((p, generation)) => invalidated(self.cpus.cpus(), p as nat, generation as nat),
            None => self.cpus.cpus(),
        }
    }

    /// No invalidation or drain is pending.
    pub open(super) spec fn quiet(&self) -> bool {
        self.pending is None && !self.root.drain
    }

    /// The table's frames, children, and last generation are `s`'s, as are the root's address
    /// space, identity domain, and generation; the root has the default properties, and `s` has
    /// v0's shape. The root's VPs are other components'.
    pub open(super) spec fn represents(&self, s: State) -> bool {
        &&& s.frames == self.frames@
        &&& s.last_gen == self.generation as nat
        &&& s.partitions.contains_key(ROOT)
        &&& s.partitions[ROOT].props == default_props()
        &&& s.partitions[ROOT].aspace == self.root.ept.view()
        &&& s.partitions[ROOT].ept_gen == self.root.generation as nat
        &&& s.domains[ROOT_DOMAIN] == (Domain { owner: ROOT, map: self.root.iommu.view() })
        &&& forall|p: PartitionId|
            p != ROOT ==> (#[trigger] s.partitions.contains_key(p) <==> self.live(p))
        &&& forall|p: PartitionId| #[trigger] self.live(p) ==> s.partitions[p] == self.child_view(p)
        &&& v0(s)
    }
}

} // verus!
