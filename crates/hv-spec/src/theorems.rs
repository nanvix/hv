// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The top-level theorems (§6.2), stated over the abstract model.
//!
//! The memory theorems, T1–T3 and T10, are predicates over a state, and the invariant implies
//! them.
use vstd::prelude::*;

use crate::prim::*;
use crate::state::*;

pub mod proofs;

verus! {

/// T1, child memory isolation: no frame is ever reachable by two different children, from a CPU
/// or by DMA.
pub open spec fn t1_child_memory_isolation(s: State) -> bool {
    forall|p: PartitionId, q: PartitionId, f: Frame|
        #![trigger s.reaches(p, f), s.reaches(q, f)]
        s.is_child(p) && s.is_child(q) && p != q && s.reaches(p, f) ==> !s.reaches(q, f)
}

/// T2, hv integrity: no address space (EPT) or device domain (IOMMU) translates to an
/// hv-owned frame.
pub open spec fn t2_hv_integrity(s: State) -> bool {
    &&& forall|p: PartitionId, g: Gfn|
        #![trigger s.aspace(p)[g]]
        s.partitions.contains_key(p) && s.aspace(p).contains_key(g) ==> !s.hv_owned(
            s.aspace(p)[g].frame,
        )
    &&& forall|d: DomainId, g: Gfn|
        #![trigger s.domains[d].map[g]]
        s.domains.contains_key(d) && s.domains[d].map.contains_key(g) ==> !s.hv_owned(
            s.domains[d].map[g].frame,
        )
}

/// The frames the root may reach (T3): root-owned or shared frames, and the `Reserved` ones,
/// which are the permitted MMIO and the firmware-reserved ranges designated root-accessible (ACPI
/// tables, RMRRs). Never hv's frames or its pool. The frame table makes the designation: hv passes
/// the permitted ranges through as `Reserved`, and the ranges and MMIO it keeps, such as the IOMMU
/// registers, are `Hv`.
pub open spec fn root_may_reach(s: State, f: Frame) -> bool {
    s.frames.contains_key(f) && match s.frames[f] {
        FrameState::Root | FrameState::Shared { .. } | FrameState::Reserved => true,
        FrameState::Hv | FrameState::HvPool { .. } => false,
    }
}

/// T3, root confinement, for the CPU view and the DMA view alike: every translation of the
/// root's address space (its identity EPT) and every translation of its device domains (VT-d)
/// reaches a frame the root may reach. Its devices may reach frames mapped into children, since
/// child RAM stays in the root's identity domain: children trust the root.
pub open spec fn t3_root_confinement(s: State) -> bool {
    &&& forall|g: Gfn| #[trigger]
        s.aspace(ROOT).contains_key(g) ==> root_may_reach(s, s.aspace(ROOT)[g].frame)
    &&& forall|d: DomainId, g: Gfn|
        #![trigger s.domains[d].map.contains_key(g)]
        s.domains.contains_key(d) && s.domains[d].owner == ROOT && s.domains[d].map.contains_key(g)
            ==> root_may_reach(s, s.domains[d].map[g].frame)
}

/// T10, child confinement: a child reaches, from a CPU or by DMA, only frames it owns or that
/// are `Shared(Root, itself)`. §4.5's frame states give children no frames of their own, so
/// these are the frames shared with it.
pub open spec fn t10_child_confinement(s: State) -> bool {
    forall|p: PartitionId, f: Frame| #[trigger]
        s.reaches(p, f) && s.is_child(p) ==> s.frames.contains_key(f) && s.frames[f] == (
        FrameState::Shared { child: p })
}

} // verus!
