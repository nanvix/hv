// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;

verus! {

impl FrameState {
    /// hv owns the frame: its own memory, or a deposited frame (T2).
    pub open spec fn is_hv(self) -> bool {
        self is Hv || self is HvPool
    }

    /// The root may access the frame (T3): root-owned, shared, or reserved and MMIO.
    pub open spec fn root_accessible(self) -> bool {
        self is Root || self is Shared || self is Reserved
    }
}

impl Cpu {
    /// The EPT generation this CPU last flushed for partition `p`.
    pub open spec fn flushed_gen(self, p: PartitionId) -> nat {
        if self.flushed.contains_key(p) {
            self.flushed[p]
        } else {
            0
        }
    }

    /// This CPU after it invalidates partition `p`'s translations (INVEPT, and INVVPID for its
    /// VPIDs) and records `generation`.
    #[verifier::inline]
    pub open spec fn flush(self, p: PartitionId, generation: nat) -> Cpu {
        Cpu {
            flushed: self.flushed.insert(p, generation),
            tlb: self.tlb.filter(|e: TlbEntry| e.partition != p),
            ..self
        }
    }

    /// This CPU as it enters partition `p`, whose generation is `generation`: it flushes first if
    /// its flushed generation is behind (§4.5).
    #[verifier::inline]
    pub open spec fn catch_up(self, p: PartitionId, generation: nat) -> Cpu {
        if self.flushed_gen(p) < generation {
            self.flush(p, generation)
        } else {
            self
        }
    }
}

/// The CPUs with the lowest index among the threads of their core under `cores`: one thread per
/// core, whatever the topology. hv's boot picks the CPUs that run guests among them, since it
/// lists each core's first thread before every sibling (docs/architecture/boot.md), and a set of
/// them meets `invariant::threads` with SMT off (`system::proofs::lemma_threads`).
pub open spec fn first_threads(cores: Map<CpuId, nat>) -> Set<CpuId> {
    cores.dom().filter(
        |c: CpuId|
            forall|d: CpuId| #[trigger] cores.contains_key(d) && cores[d] == cores[c] ==> c <= d,
    )
}

/// The identity map, with rights `perms`, over the frames the root may access (§4.2).
pub open spec fn root_identity(frames: Map<Frame, FrameState>, perms: Perms) -> Map<Gfn, Mapping> {
    Map::new(
        frames.dom().filter(|f: Frame| frames[f].root_accessible()),
        |f: Frame| Mapping { frame: f, perms },
    )
}

/// The frames of the ECAM pages of the PCI functions that hv hides from the root
/// (`RootIntercepts::hidden`), on segment 0 (`Platform::ecam`).
pub open spec fn hidden_pages(platform: Platform) -> Set<Frame> {
    match platform.ecam {
        Some(e) => ecam_pages(e, platform.root_intercepts.hidden).to_set(),
        None => Set::empty(),
    }
}

/// The frames of the ECAM pages of the PCI functions with DeviceIDs `ids`, from segment 0's
/// ECAM frame `e` for bus 0, device 0, and function 0 (`Platform::ecam`).
pub open spec fn ecam_pages(e: nat, ids: Seq<nat>) -> Seq<Frame> {
    ids.map_values(|d: nat| (e + d) as nat)
}

/// The root's address space (§4.2): the identity map, with all rights, over the frames the root
/// may access, but the frame of all ones (`Platform::ones`), which it maps read-only at the hidden
/// functions' ECAM pages instead, and nowhere else. Those pages' own frames are hv's, so the
/// identity leaves them out.
pub open spec fn root_space(frames: Map<Frame, FrameState>, platform: Platform) -> Map<
    Gfn,
    Mapping,
> {
    match platform.ones {
        Some(o) => root_identity(frames, Perms::all()).remove(o).union_prefer_right(
            Map::new(
                hidden_pages(platform),
                |g: Gfn| Mapping { frame: o, perms: Perms::read_only() },
            ),
        ),
        None => root_identity(frames, Perms::all()),
    }
}

/// The root's identity domain (§4.2): the identity map, with a device domain's rights, over the
/// frames the root may access, but the frame of all ones, so that no device rewrites it.
pub open spec fn root_domain(frames: Map<Frame, FrameState>, platform: Platform) -> Map<
    Gfn,
    Mapping,
> {
    match platform.ones {
        Some(o) => root_identity(frames, Perms::dma()).remove(o),
        None => root_identity(frames, Perms::dma()),
    }
}

impl State {
    #[verifier::inline]
    pub open spec fn is_child(self, p: PartitionId) -> bool {
        p != ROOT && self.partitions.contains_key(p)
    }

    #[verifier::inline]
    pub open spec fn aspace(self, p: PartitionId) -> Map<Gfn, Mapping> {
        self.partitions[p].aspace
    }

    #[verifier::inline]
    pub open spec fn has_vp(self, v: VpRef) -> bool {
        self.partitions.contains_key(v.partition) && self.partitions[v.partition].vps.contains_key(
            v.index,
        )
    }

    #[verifier::inline]
    pub open spec fn vp(self, v: VpRef) -> Vp {
        self.partitions[v.partition].vps[v.index]
    }

    /// The VP that CPU `c` runs.
    #[verifier::inline]
    pub open spec fn running(self, c: CpuId) -> VpRef {
        match self.cpus[c].mode {
            CpuMode::Root => VpRef { partition: ROOT, index: c },
            CpuMode::Child { vp, .. } => vp,
        }
    }

    #[verifier::inline]
    pub open spec fn hv_owned(self, f: Frame) -> bool {
        self.frames.contains_key(f) && self.frames[f].is_hv()
    }

    /// Frame `f` belongs to a VP's run page.
    pub open spec fn in_run_page(self, f: Frame) -> bool {
        exists|v: VpRef|
            #![trigger self.vp(v).run_page.contains(f)]
            self.has_vp(v) && self.vp(v).run_page.contains(f)
    }

    /// Partition `p`'s VPs can access frame `f` through its address space.
    #[verifier::inline]
    pub open spec fn cpu_reaches(self, p: PartitionId, f: Frame) -> bool {
        exists|g: Gfn| #[trigger] self.aspace(p).contains_key(g) && self.aspace(p)[g].frame == f
    }

    /// A device of partition `p` can access frame `f` by DMA.
    #[verifier::inline]
    pub open spec fn dma_reaches(self, p: PartitionId, f: Frame) -> bool {
        exists|d: DomainId, g: Gfn|
            #![trigger self.domains[d].map.contains_key(g)]
            {
                &&& self.domains.contains_key(d)
                &&& self.domains[d].owner == p
                &&& self.domains[d].map.contains_key(g)
                &&& self.domains[d].map[g].frame == f
            }
    }

    /// Partition `p` can reach frame `f`, from a CPU or by DMA.
    pub open spec fn reaches(self, p: PartitionId, f: Frame) -> bool {
        self.cpu_reaches(p, f) || self.dma_reaches(p, f)
    }

    /// The partition whose domain translates device `d`'s DMA.
    #[verifier::inline]
    pub open spec fn device_owner(self, d: DeviceId) -> PartitionId {
        self.domains[self.devices[d]].owner
    }

    /// An interrupt from `source` may be pending for VP `v` (T5): it comes from `v`'s own
    /// partition, from its VMM or the VMM's PIC, from a device assigned to its partition, or, for
    /// the root only, from the platform.
    #[verifier::inline]
    pub open spec fn permitted_source(self, v: VpRef, source: IrqSource) -> bool {
        match source {
            IrqSource::Vp { from } => from.partition == v.partition,
            IrqSource::Vmm => v.partition != ROOT,
            IrqSource::Pic => v.partition != ROOT,
            IrqSource::Device { device } => {
                self.devices.contains_key(device) && self.device_owner(device) == v.partition
            },
            IrqSource::Platform => v.partition == ROOT,
        }
    }

    /// A cached CPU translation is current: the partition's address space maps the same frame,
    /// with at least the same rights.
    #[verifier::inline]
    pub open spec fn tlb_current(self, e: TlbEntry) -> bool {
        &&& self.partitions.contains_key(e.partition)
        &&& self.aspace(e.partition).contains_key(e.gfn)
        &&& self.aspace(e.partition)[e.gfn].frame == e.mapping.frame
        &&& e.mapping.perms.within(self.aspace(e.partition)[e.gfn].perms)
    }

    /// A cached DMA translation is current: the domain maps the same frame, with at least the
    /// same rights.
    #[verifier::inline]
    pub open spec fn iotlb_current(self, e: IotlbEntry) -> bool {
        &&& self.domains.contains_key(e.domain)
        &&& self.domains[e.domain].map.contains_key(e.gfn)
        &&& self.domains[e.domain].map[e.gfn].frame == e.mapping.frame
        &&& e.mapping.perms.within(self.domains[e.domain].map[e.gfn].perms)
    }

    /// This state with partition `p` replaced.
    #[verifier::inline]
    pub open spec fn with_partition(self, p: PartitionId, part: Partition) -> State {
        State { partitions: self.partitions.insert(p, part), ..self }
    }

    /// This state with VP `v` replaced.
    #[verifier::inline]
    pub open spec fn with_vp(self, v: VpRef, vp: Vp) -> State {
        self.with_partition(
            v.partition,
            Partition {
                vps: self.partitions[v.partition].vps.insert(v.index, vp),
                ..self.partitions[v.partition]
            },
        )
    }
}

/// Pending events `events` hold at most one of the VMM's PIC's (`IrqSource::Pic`), with an
/// external interrupt's vector, from 16 to 255: the run page holds one vector, which DispatchVp
/// makes a stage B VP's PIC event (`hypercall::vp::input_events`).
pub open spec fn pic_one(events: Set<Event>) -> bool {
    forall|e: Event| #[trigger] events.contains(e) && e.source is Pic ==> pic_lone(events, e)
}

/// PIC event `e` is the only one that pending events `events` hold, and its vector is an external
/// interrupt's, from 16 to 255.
pub open spec fn pic_lone(events: Set<Event>, e: Event) -> bool {
    &&& 16 <= e.vector < 256
    &&& forall|f: Event| #[trigger] events.contains(f) && f.source is Pic ==> f == e
}

/// The PIC events of pending events `after` are `before`'s, or one alone (`pic_lone`), as a step
/// leaves them that drops events, adds events from other sources, or makes the run page's vector
/// the VP's only PIC event.
pub open spec fn pic_from(before: Set<Event>, after: Set<Event>) -> bool {
    forall|e: Event| #[trigger]
        after.contains(e) && e.source is Pic ==> before.contains(e) || pic_lone(after, e)
}

} // verus!
